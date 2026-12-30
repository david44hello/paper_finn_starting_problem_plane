-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusBuildStokes

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.AnnulusBuild

/-! Short-time comparison in L² using the tested Duhamel identity
and the diagonal gradient bound of the window argument. The constants
are independent of the starting time. -/

variable {K Ω : Set Plane} {T : Evolution} {Q : Window.Projection}
  {a τ : ℝ} {h : Speed} {f g : Field}

private theorem tested_diff {v w : Field} {G : Flow} {d : Speed} {B : ℝ → ℝ≥0∞}
    (ht : Window.Tested Ω 2 τ v w d G)
    (hv : MemLp v 2 (dx Ω)) (hw : MemLp w 2 (dx Ω))
    (hd : ∀ t, ‖d t‖ₑ ≤ 1)
    (hb : ∀ u ∈ Ioo 0 τ, MemLp (G u) 2 (dx Ω) ∧ eLpNorm (G u) 2 (dx Ω) ≤ B u) :
    eLpNorm (v-w) 2 (dx Ω) ≤ ∫⁻ u in Ioo 0 τ, B u := by
  have : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  have H := Window.norm_le_of_test (C := ∫⁻ u in Ioo 0 τ, B u)
    Real.HolderConjugate.two_two (hv.sub hw).aestronglyMeasurable
  rw [ENNReal.ofReal_ofNat] at H
  apply H
  intro k hk _
  have he := (ht k hk (Tested.integrable_inner hv hk)).2
  have hsub : pairing Ω (v-w) k = pairing Ω v k - pairing Ω w k := by
    simp only [pairing,Pi.sub_apply,inner_sub_left]
    exact integral_sub (Tested.integrable_inner hv hk) (Tested.integrable_inner hw hk)
  change ‖pairing Ω (v-w) k‖ₑ ≤ _
  rw [hsub,he,add_sub_cancel_left,← lintegral_mul_const' _ _ hk.eLpNorm_ne_top]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  obtain ⟨hm,hn⟩ := hb u hu
  have Hk := Window.pairing_le (Ω := Ω) (f := G u) (g := k) Real.HolderConjugate.two_two
  rw [ENNReal.ofReal_ofNat] at Hk
  rw [eNorm_mul]
  exact (mul_le_of_le_one_left (by positivity) (hd u)).trans
    ((Hk hm hk.eLpNorm_lt_top).trans (mul_le_mul_left hn _))

theorem drift_bound (hw : Window K T) (hs : Window.Stokes K T) (hq : Window.Helmholtz K Q)
    (hc : Window.Composition K T) (hg : Window.WeightedGradient K T)
    (hf : Window.Formulas K T Q) (ha : a ∈ Ioc (0:ℝ) (1/4)) (hm : MeasurableSpeed h)
    (hu : Datum (exterior K a) f) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ s : ℝ, ∀ τ ∈ Ioc (0:ℝ) 1,
      eLpNorm (T.forward a h (s+τ) s f - T.forward a 0 τ 0 f) 2 (dx (exterior K a)) ≤
        ENNReal.ofReal (τ ^ (1/2:ℝ) / (1/2)) * B := by
  let Ω := exterior K a
  obtain ⟨L,hL,H⟩ := Window.diagonal_gradient hg (Window.duhamelLow hs hq hc hg hf)
    false one_pos (by norm_num : (1:ℝ) < 2) le_rfl
  obtain ⟨P,_,J⟩ := hq 2 (by norm_num)
  obtain ⟨C,_,A⟩ := hw 1 one_pos 2 (by norm_num) (ENNReal.ofReal 2) le_rfl
  rw [ENNReal.ofReal_ofNat] at J
  let B := ENNReal.ofReal C * (ENNReal.ofReal P * (ENNReal.ofReal L * eLpNorm f 2 (dx Ω)))
  have hB : B < ⊤ := by
    have h₂ : eLpNorm f 2 (dx Ω) < ⊤ := hu.1.eLpNorm_lt_top
    unfold B
    finiteness
  refine ⟨B,hB,fun s τ hτ => ?_⟩
  have Ht := (hf false a ha h hm s τ hτ.1 2 (by norm_num) f
    ⟨by simpa using hu.1,hu.2⟩).1 2 le_rfl le_rfl false 0
  norm_num [Window.component,Window.flow,Real.conjExponent] at Ht
  have Hv := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hm
    (lt_add_of_pos_right s hτ.1) hu.1 hu.2).1
  have he : ENNReal.ofReal (τ ^ (1/2:ℝ) / (1/2)) * B =
      ∫⁻ u in Ioo 0 τ, ENNReal.ofReal (u ^ (-(1/2:ℝ))) * B := by
    rw [lintegral_mul_const' _ _ hB.ne,Window.lintegral_power hτ.1 (by norm_num)]
    norm_num
  rw [he]
  refine tested_diff Ht Hv (stokes_mem hw ha hu hτ.1) (fun u => Window.signedSpeed_le hm false (s+u)) ?_
  intro u hu'
  have hd := H a ha h hm s f ⟨by simpa using hu.1,hu.2⟩ u ⟨hu'.1,hu'.2.le.trans hτ.2⟩
  simp only [Window.output,Window.flow,↓reduceIte,Bool.false_eq_true,
    ENNReal.ofReal_ofNat,ENNReal.ofReal_mul hL.le] at hd
  have hx := (Window.dx_norm_le 0 _ _ _).trans hd
  have hx' := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hx.trans_lt
    (ENNReal.mul_lt_top (by finiteness) hu.1.eLpNorm_lt_top))
  obtain ⟨hp,hd',hb⟩ := J a ha _ hx'
  have ha' := (A a ha 0 zero_speed u τ
    ⟨sub_pos.mpr hu'.2,(sub_le_self _ hu'.1.le).trans hτ.2⟩).1
      (Q a (Dx 0 (T.forward a h (s+u) s f)))
  rw [Window.decay_diagonal (by norm_num),mul_one,ENNReal.ofReal_ofNat] at ha'
  refine ⟨(Tested.velocity_mem hw (by norm_num) (by finiteness) ha zero_speed hu'.2 hp hd').1,
    (ha' hp hd').1.trans ((mul_le_mul_right (hb.trans (mul_le_mul_right hx _)) _).trans_eq ?_)⟩
  unfold B Ω
  ac_rfl

/-- Compare two restarts at their common observation time s + 2δ.
Each drift perturbation costs O(√δ). -/
theorem restart_close (hw : Window K T) (hs : Window.Stokes K T) (hq : Window.Helmholtz K Q)
    (hc : Window.Composition K T) (hd : Window.Duality K T Q)
    (hg : Window.WeightedGradient K T) (hf : Window.Formulas K T Q)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hm : MeasurableSpeed h)
    (hu : MemLp f 2 (dx (exterior K a))) (hv : Datum (exterior K a) (Q a f)) (s : ℝ) :
    let V := fun t r => two (exterior K a) (T.forward a h t r (Q a f))
    Tendsto (fun r => dist (V (r+(r-s)) r) (V (r+(r-s)) s)) (𝓝[>] s) (𝓝 0) := by
  let Ω := exterior K a
  let V := fun t r => two Ω (T.forward a h t r (Q a f))
  let S := stokes K T a (Q a f)
  obtain ⟨B,hB,H⟩ := drift_bound hw hs hq hc hg hf ha hm hv
  let R := fun x : ℝ => x ^ (1/2:ℝ) / (1/2) * B.toReal
  have hr : Continuous R := by unfold R; fun_prop
  have hr' : R 0 = 0 := by simp [R]
  have hb (r x : ℝ) (hx : x ∈ Ioc (0:ℝ) 1) : dist (V (r+x) r) (S x) ≤ R x := by
    have hv' := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha hm
      (lt_add_of_pos_right r hx.1) hv.1 hv.2).1
    unfold V S stokes R
    rw [two_dist hv' (stokes_mem hw ha hv hx.1)]
    have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hB.ne) (H r x hx)
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal
      (div_nonneg (Real.rpow_nonneg hx.1.le _) (by norm_num))] at h'
    exact h'
  have he : Tendsto (fun r : ℝ => r-s) (𝓝[>] s) (𝓝 0) := by
    simpa only [id_eq,sub_self] using (tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] s) (𝓝 s)).sub_const s
  have he' := he.add he
  rw [add_zero] at he'
  have he'' : Tendsto (fun r : ℝ => r-s) (𝓝[>] s) (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨he, by
      filter_upwards [self_mem_nhdsWithin] with r h
      exact sub_pos.mpr h⟩
  have hlim := (((hr.tendsto 0).comp he).add
    ((stokes_close hw hs hd hc hf ha hu hv).comp he'')).add ((hr.tendsto 0).comp he')
  rw [hr',zero_add,zero_add] at hlim
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hlim
  filter_upwards [self_mem_nhdsWithin,he'.eventually (gt_mem_nhds one_pos)] with r hr₁ hr₂
  have h₁ : 0 < r-s := sub_pos.mpr hr₁
  have h₂ : (r-s)+(r-s) ≤ 1 := le_of_lt hr₂
  have hj := hb s ((r-s)+(r-s)) ⟨add_pos h₁ h₁,h₂⟩
  rw [show s + (r-s+(r-s)) = r+(r-s) by ring,dist_comm] at hj
  refine (dist_triangle _ (S (r-s+(r-s))) _).trans (add_le_add ?_ hj)
  exact (dist_triangle _ (S (r-s)) _).trans (add_le_add (hb r _ ⟨h₁,by linarith⟩) le_rfl)

end Finn.AnnulusBuild
