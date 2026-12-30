-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VolterraTopTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal

namespace Finn.VolterraTop
open Window

/-! Endpoint smoothing for the constructed velocity. All occurrences of the
column term use positive lag. The speed is evaluated at the source time. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection}
  {a q k t : ℝ} {f w : Field} {d : Speed} {V G : Flow}

private theorem estimate_tested {B : ℝ → ℝ≥0∞}
    (he : Window.Tested Ω 1 t f w d G) (hf : AEStronglyMeasurable f (dx Ω))
    (hd : ∀ u, ‖d u‖ ≤ 1)
    (hG : ∀ u ∈ Ioo 0 t, eLpNorm (G u) ⊤ (dx Ω) ≤ B u) :
    eLpNorm f ⊤ (dx Ω) ≤ eLpNorm w ⊤ (dx Ω) + ∫⁻ u in Ioo 0 t, B u := by
  let : SigmaFinite (dx Ω) := by unfold dx; infer_instance
  apply norm_top_le_of_test hf
  intro g hg hi
  change ‖pairing Ω f g‖ₑ ≤ _
  rw [(he g hg hi).2, add_mul, ← lintegral_mul_const' _ _ hg.eLpNorm_ne_top]
  refine (eNorm_add_le _ _).trans (add_le_add (pairing_top_le hg)
    ((eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)))
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with u hu
  have hdu : ‖d u‖ₑ ≤ 1 := by rw [← ofReal_norm]; exact ENNReal.ofReal_le_one.mpr (hd u)
  rw [eNorm_mul]
  exact (mul_le_of_le_one_left (by positivity) hdu).trans
    ((pairing_top_le hg).trans (mul_le_mul_left (hG u hu) _))

namespace Inputs

variable [Fact (1 ≤ ENNReal.ofReal q)]

/-- Both conclusions are for any velocity representative. In particular,
neither membership in L∞ nor the high-exponent formula is an input. -/
theorem endpoint (H : Laws K T P) (hq : 2 < q) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ {a : ℝ} (D : Inputs K T P a q) {d : Speed}, Drift d →
      ∀ {f : Field}, Good (exterior K a) q f → ∀ {v}, D.Solves d f v →
      ∀ {V : Flow}, (∀ r : ℝ, 0 < r → ⇑(v r) =ᵐ[dx (exterior K a)] V r) →
      ∀ t ∈ Ioc 0 k,
        Window.Tested (exterior K a) 1 t (V t) (T.forward a 0 t 0 f) (fun u => d (t-u))
          (fun u => T.divergence a 0 t (t-u) (column (V (t-u)))) ∧
        eLpNorm (V t) ⊤ (dx (exterior K a)) ≤
          ENNReal.ofReal (C * decay t q ⊤ 0) * eLpNorm f (ENNReal.ofReal q) (dx (exterior K a)) := by
  obtain ⟨A, ha, hA⟩ := H.stokes.2 q hq
  obtain ⟨B, hb, hB⟩ := H.derivative_top hk hq
  obtain ⟨L, hl, hL⟩ := solution_bound H hq hk
  obtain ⟨Z, hz, hZ⟩ := top_kernel hq hk
  refine ⟨A + Z * (B * L), by positivity, ?_⟩
  intro a D d hd f hf v hv V he t ht
  let Ω := exterior K a
  let N := eLpNorm f (ENNReal.ofReal q) (dx Ω)
  let G := fun u => T.divergence a 0 t (t-u) (column (V (t-u)))
  let R := ENNReal.ofReal (B * L) * N
  let M := fun u => ENNReal.ofReal (decay u q ⊤ (1/2)) * R
  have hN : N < ⊤ := hf.1.eLpNorm_lt_top
  have hR : R < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN
  have hm : Measurable M := by unfold M decay; fun_prop
  have hM : (∫⁻ u in Ioo 0 t, M u) ≤ ENNReal.ofReal (Z * decay t q ⊤ 0) * R := by
    unfold M
    rw [lintegral_mul_const' _ _ hR.ne]
    exact mul_le_mul_left (hZ t ht) _
  have hG (u : ℝ) (hu : u ∈ Ioo 0 t) : eLpNorm (G u) ⊤ (dx Ω) ≤ M u := by
    have ht' : t-u ∈ Ioc 0 k :=
      ⟨sub_pos.mpr hu.2, (sub_le_self _ hu.1.le).trans ht.2⟩
    have hτ : t-(t-u) ∈ Ioc 0 k := by
      rw [sub_sub_cancel]
      exact ⟨hu.1, hu.2.le.trans ht.2⟩
    have h := hB a D.scale _ _ hτ _ ((Lp.memLp (v (t-u))).ae_eq (he _ ht'.1))
    rw [sub_sub_cancel, ← eLpNorm_congr_ae (he _ ht'.1), ← Lp.eNorm_def] at h
    refine h.trans ((mul_le_mul_right (hL D hd hf hv _ ht') _).trans_eq ?_)
    unfold M R N
    rw [ENNReal.ofReal_mul hb.le, ENNReal.ofReal_mul hb.le]
    ac_rfl
  have hw := hA a D.scale 0 t ht.1 f hf.1 hf.2
  rw [sub_zero] at hw
  have hw' := (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr
    (hw.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hN))
  have test : Window.Tested Ω 1 t (V t) (T.forward a 0 t 0 f) (fun u => d (t-u)) G :=
    test_one (p := ENNReal.ofReal (Real.conjExponent q))
      (fun _ hg => D.test_lag hf hv he ht.1 hg) (fun _ => hd.2 _) hw' hG hm
      (hM.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hR))
  refine ⟨test, (estimate_tested test (D.good hf hv he ht.1).1.aestronglyMeasurable
    (fun _ => hd.2 _) hG).trans ((add_le_add hw hM).trans_eq ?_)⟩
  have := decay_pos ht.1 q ⊤ 0
  unfold R N Ω
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity), add_mul]
  congr 1
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), mul_right_comm Z]

variable (D : Inputs K T P a q) {v : ℝ → X (exterior K a) q}

theorem tested (hd : Drift d) (hf : Good (exterior K a) q f) (hv : D.Solves d f v)
    (he : ∀ r : ℝ, 0 < r → ⇑(v r) =ᵐ[dx (exterior K a)] V r)
    (ht : 0 < t) :
    Window.Tested (exterior K a) 1 t (V t) (T.forward a 0 t 0 f) (fun u => d (t-u))
      (fun u => T.divergence a 0 t (t-u) (column (V (t-u)))) := by
  obtain ⟨_, _, h⟩ := endpoint D.laws D.high ht
  exact (h D hd hf hv he t ⟨ht, le_rfl⟩).1

theorem mem_top (hd : Drift d) (hf : Good (exterior K a) q f) (hv : D.Solves d f v)
    (he : ∀ r : ℝ, 0 < r → ⇑(v r) =ᵐ[dx (exterior K a)] V r)
    (ht : 0 < t) : MemLp (V t) ⊤ (dx (exterior K a)) := by
  obtain ⟨_, _, h⟩ := endpoint D.laws D.high ht
  exact (memLp_iff_eLpNorm_of_ne_zero ENNReal.top_ne_zero).mpr
    ((h D hd hf hv he t ⟨ht, le_rfl⟩).2.trans_lt
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf.1.eLpNorm_lt_top))

/-- Once endpoint membership is known, the left pairing is integrable
for every L¹ test, without any extra hypothesis on that pairing. -/
theorem test_lag_one (hd : Drift d) (hf : Good (exterior K a) q f) (hv : D.Solves d f v)
    (he : ∀ r : ℝ, 0 < r → ⇑(v r) =ᵐ[dx (exterior K a)] V r)
    (ht : 0 < t) {g : Field} (hg : MemLp g 1 (dx (exterior K a))) :
    let Ω := exterior K a
    let F := fun u => d (t-u) * pairing Ω (T.divergence a 0 t (t-u) (column (V (t-u)))) g
    Integrable (fun y => inner ℝ (V t y) (g y)) (dx Ω) ∧ IntegrableOn F (Ioo 0 t) ∧
      pairing Ω (V t) g = pairing Ω (T.forward a 0 t 0 f) g + ∫ u in Ioo 0 t, F u := by
  have hi : Integrable (fun y => inner ℝ (V t y) (g y)) (dx (exterior K a)) :=
    memLp_one_iff_integrable.mp
      ((innerSL ℝ (E := Vec)).memLp_of_bilin 1 (D.mem_top hd hf hv he ht) hg)
  exact ⟨hi, D.tested hd hf hv he ht g hg hi⟩

end Inputs
end Finn.VolterraTop
