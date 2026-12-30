-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.ProbeIntegral
public import Finn.ProbePast

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Probe


open VolterraJoint
variable {K V W : Set Plane} {T : Evolution} {P : Window.Projection} {E : Field}
  {Q : ℕ → Trajectory} {t r : ℕ → ℝ} {g v : ℕ → Field} {B D : ℝ≥0∞}

theorem tested (A : Operators K T P) (hE : Lift E) (hv : VanishingBody K T)
    (hp : LiftMild.ProjectedRegular K T) (ht : EnergyTest.Testing K)
    (hs : MildWeak.SpatialLaws K T) (hd : Compact.SequenceData K T E Q t)
    (R : Region K Q V W) (G : Tests V g B) :
    Tendsto (fun n => Weak.dot (Compact.slice K Q t n) (g n)) atTop (𝓝 0) := by
  have h₀ := past A hE hd R G
  have h₁ := loads A hE hd R G
  have h₂ := drives A hE hv hp ht hs hd R G
  obtain ⟨b⟩ := Smoothing.bounds A.window A.helmholtz
    (Smoothing.projected_of_laws A.project) one_pos (le_refl (4:ℝ))
  obtain ⟨D,hD,hg⟩ := G.lower R.compact (p := 4/3) (by norm_num)
    (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
  have hvol : Tendsto (fun n => ∫ r in Ioo (t n-1) (t n),
      Tested.combined K T E (Q n) (t n) (g n) r) atTop (𝓝 0) := by
    apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
    have hgain : Smoothing.gain 1 4 ≠ ⊤ := ENNReal.ofReal_ne_top
    have hb := ENNReal.Tendsto.const_mul (a := Smoothing.gain 1 4)
      (ENNReal.Tendsto.const_mul hd.vanish (Or.inr b.bfin.ne)) (Or.inr hgain)
    have hc := (ENNReal.Tendsto.mul_const hb (Or.inr hD.ne)).add
      (ENNReal.Tendsto.const_mul (a := 2) h₁ (Or.inr (by norm_num)))
    simp only [zero_mul,mul_zero,add_zero] at hc
    exact tendsto_const_nhds.squeeze hc (fun _ => zero_le) fun n =>
      volume_bound b hE (hd.solution n) (hd.times n) (G.mem n _) (hg n)
  have hdrive : Tendsto (fun n => ∫ r in Ioo (t n-1) (t n),
      Tested.acceleration K T E (Q n) (t n) (g n) r ∂(Q n).h.measure) atTop (𝓝 0) := by
    apply tendsto_zero_iff_eNorm_tendsto_zero.mpr
    exact tendsto_const_nhds.squeeze h₂ (fun _ => zero_le) fun n => drive_bound (hd.solution n)
  let c (n : ℕ) := (Q n).lam * (Q n).h (t n)
  have hc (n) : c n ∈ Icc (0:ℝ) 1 := by
    have hn := (hd.solution n).2.1
    have hd' := Weak.drive_bounds (hd.solution n).2.2.1 (t n)
    exact ⟨mul_nonneg hn.1 hd'.1,(mul_le_of_le_one_right hn.1 hd'.2).trans hn.2⟩
  have he := scaled G (Tested.lift_memLp hE) hc
  have hl := ((h₀.add hvol).add hdrive).sub he
  simp only [add_zero, sub_zero] at hl
  refine hl.congr' ?_
  filter_upwards [R.away,R.pair G (fun n => c n • E)] with n hn hpair
  have hq := hd.solution n
  have hlt := sub_lt_self (t n) one_pos
  have hgt : SmoothTest (exterior K (Q n).a) (g n) :=
    ⟨(G.smooth n).1,(G.smooth n).2.1,(G.smooth n).2.2.trans (R.sub.trans hn)⟩
  have hm := (hq.2.2.2.2.2.2.2.2 _ (Tested.earlier hq.2.2.1 (hd.times n) hlt)
    _ (hd.times n) hlt _ hgt).2.2
  have := Tested.conjugate
  have hg' := (G.mem n (4/3)).restrict (exterior K (Q n).a)
  have hz := Tested.pairing_add
    (Tested.integrable_inner (Tested.velocity_memLp hq (hd.times n)) hg')
    (Tested.integrable_inner (((Tested.lift_memLp (p := 4) hE).restrict _).const_smul (c n)) hg')
  have hslice := Tested.dot_indicator_left (Tested.measurable_exterior A.body (Q n).a)
    ((Q n).v (t n)) (g n)
  rw [← hpair, Compact.slice, hslice]
  exact ((congrArg (fun x => x - pairing (exterior K (Q n).a) (c n • E) (g n))
    (hm.symm.trans hz))).trans (add_sub_cancel_right _ _)

end Finn.Probe
