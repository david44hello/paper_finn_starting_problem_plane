-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusBuildOrbits

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.AnnulusBuild

/-! On a projected datum the zero-drift orbit has a Hankel inner
product: it depends only on the sum of the times. Thus its squared
norm is midpoint convex and, being bounded above, nonincreasing.
This controls the difference of the orbit at δ and 2δ without
specifying the strong trace at zero. -/

variable {K Ω : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a x y : ℝ} {f g : Field}

open Classical in
def two (Ω : Set Plane) (f : Field) : Lp Vec 2 (dx Ω) :=
  if hf : MemLp f 2 (dx Ω) then hf.toLp f else 0

theorem two_inner (hf : MemLp f 2 (dx Ω)) (hg : MemLp g 2 (dx Ω)) :
    inner ℝ (two Ω f) (two Ω g) = pairing Ω f g := by
  rw [two,two,dite_eq_left hf,dite_eq_left hg,L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with z h₁ h₂
  rw [h₁,h₂]

theorem two_dist (hf : MemLp f 2 (dx Ω)) (hg : MemLp g 2 (dx Ω)) :
    dist (two Ω f) (two Ω g) = (eLpNorm (f-g) 2 (dx Ω)).toReal := by
  rw [dist_eq_norm,two,two,dite_eq_left hf,dite_eq_left hg,← MemLp.toLp_sub,Lp.norm_toLp]

theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩

theorem stokes_mem (hw : Window K T) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hf : Datum (exterior K a) f)
    (hx : 0 < x) : MemLp (T.forward a 0 x 0 f) 2 (dx (exterior K a)) :=
  (Tested.velocity_mem hw (by norm_num) (by finiteness) ha zero_speed hx hf.1 hf.2).1

private theorem reverse_zero (hw : Window K T) (hf : Window.Formulas K T Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hg : Datum (exterior K a) g)
    (hu : MemLp f 2 (dx (exterior K a))) (x : ℝ) (hy : 0 < y) :
    pairing (exterior K a) f (T.adjoint a 0 (x+y) x g) =
      pairing (exterior K a) f (T.forward a 0 y 0 g) := by
  have hi := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha zero_speed
    (lt_add_of_pos_right x hy) hg.1 hg.2).2
  have H := (hf true a ha 0 zero_speed (-(x+y)) y hy 2 (by norm_num) g
    ⟨by simpa using hg.1,hg.2⟩).1 2 le_rfl le_rfl false 0
  simp only [Window.Tested,Window.component,Window.flow,Window.signedSpeed,
    Bool.false_eq_true,↓reduceIte,neg_neg,show -(-(x+y)+y) = x by ring,
    Pi.zero_apply,zero_mul,integral_zero,add_zero] at H
  have he := (H f (by norm_num [Real.conjExponent]; exact hu) (Tested.integrable_inner hi hu)).2
  simpa only [pairing,real_inner_comm (f _)] using he

def stokes (K : Set Plane) (T : Evolution) (a : ℝ) (g : Field) (x : ℝ) :=
  two (exterior K a) (T.forward a 0 x 0 g)

private theorem kernel (hw : Window K T) (hd : Window.Duality K T Q)
    (hc : Window.Composition K T) (hf : Window.Formulas K T Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hu : MemLp f 2 (dx (exterior K a)))
    (hg : Datum (exterior K a) (Q a f)) (hx : 0 < x) (hy : 0 < y) :
    inner ℝ (stokes K T a (Q a f) x) (stokes K T a (Q a f) y) =
      pairing (exterior K a) (T.forward a 0 (x+y) 0 (Q a f)) f := by
  have hx' := stokes_mem hw ha hg hx
  have hp := hc.1 false 2 (by norm_num) a ha 0 zero_speed 0 x hx (Q a f)
    ⟨by simpa using hg.1,hg.2⟩
  simp only [Window.velocity,Window.flow,Bool.false_eq_true,↓reduceIte] at hp
  have ht := lt_add_of_pos_right x hy
  have hm := forward_mem_two hp.2.1 hx' ht
  have h := (hd a ha 0 zero_speed x (x+y) ht 2 le_rfl 2 le_rfl f
    (by norm_num [Real.conjExponent]; exact hu)).1 false _
    ⟨by simpa using hx',hp.2.1⟩ (Tested.integrable_inner hm hu)
  simp only [Window.flow,Bool.not_false,Bool.false_eq_true,↓reduceIte,neg_neg] at h
  rw [stokes,stokes,two_inner hx' (stokes_mem hw ha hg hy),
    ← reverse_zero hw hf ha hg hx' x hy,← h]
  apply integral_congr_ae
  filter_upwards [hp.2.2 (x+y) ht] with z hz
  exact congrArg (fun v => inner ℝ v (f z)) hz.symm
where
  forward_mem_two {v : Field} (hs : Solenoidal (exterior K a) v)
      (hv : MemLp v 2 (dx (exterior K a))) (ht : x < x+y) :=
    (Tested.velocity_mem hw (by norm_num) (by finiteness) ha zero_speed ht hv hs).1

private theorem decreasing {d : ℝ → ℝ} {M : ℝ} (hb : ∀ x > 0, d x ≤ M)
    (hm : ∀ x > 0, ∀ y > 0, 2 * d ((x+y)/2) ≤ d x + d y) :
    AntitoneOn d (Ioi 0) := by
  intro x hx y hy hxy
  change 0 < x at hx
  by_contra! h
  have hpos := sub_nonneg.mpr hxy
  have hstep (n : ℕ) : d x + (2:ℝ)^n * (d y - d x) ≤ d (x + 2^n * (y-x)) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have H := hm x hx (x + 2^(n+1) * (y-x)) (by positivity)
      rw [show (x+(x+2^(n+1)*(y-x)))/2 = x+2^n*(y-x) by ring] at H
      rw [pow_succ] at H ⊢
      linarith
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt ((M-d x)/(d y-d x)) (by norm_num : (1:ℝ) < 2)
  have := (div_lt_iff₀ (sub_pos.mpr h)).mp hn
  linarith [hstep n,hb (x+2^n*(y-x)) (by positivity)]

theorem stokes_close (hw : Window K T) (hs : Window.Stokes K T)
    (hd : Window.Duality K T Q) (hc : Window.Composition K T) (hf : Window.Formulas K T Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hu : MemLp f 2 (dx (exterior K a)))
    (hg : Datum (exterior K a) (Q a f)) :
    let V := stokes K T a (Q a f)
    Tendsto (fun r => dist (V r) (V (r+r))) (𝓝[>] 0) (𝓝 0) := by
  let V := stokes K T a (Q a f)
  let d := fun r => ‖V r‖ ^ 2
  have hk (x y : ℝ) (hx : 0 < x) (hy : 0 < y) :
      inner ℝ (V x) (V y) = d ((x+y)/2) := by
    have hz : 0 < (x+y)/2 := by positivity
    unfold d
    rw [← real_inner_self_eq_norm_sq]
    unfold V
    rw [kernel hw hd hc hf ha hu hg hx hy,kernel hw hd hc hf ha hu hg hz hz,add_halves]
  obtain ⟨C,_,H⟩ := hs.1 false 2 (by norm_num) 2 le_rfl le_rfl
  let B := ENNReal.ofReal C * eLpNorm (Q a f) 2 (dx (exterior K a))
  have hb (x : ℝ) (hx : 0 < x) : d x ≤ B.toReal ^ 2 := by
    have h := H a ha 0 x hx _ (by simpa using hg.1) hg.2
    simp only [Window.loss,Window.output,Bool.false_eq_true,↓reduceIte] at h
    rw [Window.decay_diagonal (by norm_num),mul_one,ENNReal.ofReal_ofNat] at h
    unfold d V stokes two
    rw [dite_eq_left (stokes_mem hw ha hg hx),Lp.norm_toLp]
    exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hg.1.eLpNorm_ne_top) h) _
  have he := decreasing hb (fun x hx y hy => by
    have h := sq_nonneg ‖V x - V y‖
    rw [norm_sub_sq_real,hk x y hx hy] at h
    change 0 ≤ d x - 2 * d _ + d y at h
    linarith)
  let S := d '' Ioi 0
  have hS : S.Nonempty := ⟨d 1,1,one_pos,rfl⟩
  have hB : BddAbove S := ⟨_,forall_mem_image.mpr hb⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨_,⟨z,hz,rfl⟩,hz'⟩ := exists_lt_of_lt_csSup hS
    (sub_lt_self (sSup S) (show 0 < ε ^ 2 / 2 by positivity))
  change 0 < z at hz
  filter_upwards [self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (half_pos hz))] with r hr hr'
  change 0 < r at hr
  change r < z / 2 at hr'
  change dist (dist (V r) (V (r+r))) 0 < ε
  rw [Real.dist_eq,sub_zero,abs_of_nonneg dist_nonneg,dist_eq_norm]
  have h₁ := he (show (r+(r+r))/2 ∈ Ioi (0:ℝ) from by rw [mem_Ioi]; positivity)
    (mem_Ioi.mpr hz) (by linarith)
  have h₂ := he (mem_Ioi.mpr hr) (mem_Ioi.mpr (add_pos hr hr)) (by linarith)
  have h₃ : d r ≤ sSup S := le_csSup hB ⟨r,hr,rfl⟩
  have h₄ : ‖V r - V (r+r)‖ ^ 2 < ε ^ 2 := by
    rw [norm_sub_sq_real,hk _ _ hr (add_pos hr hr)]
    change d r - 2 * d _ + d (r+r) < _
    linarith
  nlinarith

end Finn.AnnulusBuild
