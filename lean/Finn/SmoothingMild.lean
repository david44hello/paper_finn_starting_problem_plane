-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.SmoothingTest
public import Finn.SmoothingIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Smoothing

/-! The integral in (9) is represented by the difference of the terminal
field and the propagated initial field. Both are known in L⁴, so this
difference is defined independently of any higher integrability. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {E g : Field} {Q : Trajectory} {k r s t : ℝ}

private theorem time_pairing (hr : 4 ≤ r) (hg : SmoothTest Ω g)
    (U : Flow) (μ : Measure ℝ) :
    ‖∫ u, pairing Ω (U u) g ∂μ‖ₑ ≤
      (∫⁻ u, eLpNorm (U u) (ENNReal.ofReal r) (dx Ω) ∂μ) *
        eLpNorm g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) := by
  have h := Real.HolderConjugate.conjExponent (show 1 < r by linarith)
  have hgm : MemLp g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  rw [← lintegral_mul_const' _ _ hgm.eLpNorm_lt_top.ne]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono ?_)
  intro u
  rcases lt_or_eq_of_le (le_top : eLpNorm (U u) (ENNReal.ofReal r) (dx Ω) ≤ ⊤) with hu|hu
  · exact Window.pairing_le h
      ((memLp_iff_eLpNorm_of_pos (ENNReal.ofReal_pos.mpr h.pos)).mpr hu) hgm.eLpNorm_lt_top
  by_cases hz : eLpNorm g (ENNReal.ofReal (Real.conjExponent r)) (dx Ω) = 0
  · have he := (eLpNorm_eq_zero_iff (ENNReal.ofReal_pos.mpr h.symm.pos).ne').mp hz
    have he' : pairing Ω (U u) g = 0 := by
      apply integral_eq_zero_of_ae
      filter_upwards [he] with y hy
      simp [hy]
    simp [he']
  · simp only [hu, ENNReal.top_mul hz, le_top]

private theorem forward_four (hw : Window K T) (hE : Lift E) (hq : Q.Solution K T E)
    (hs : s ∈ Q.I) (hst : s < t) :
    MemLp (T.forward Q.a Q.h t s (Q.z E s)) 4 (dx (exterior K Q.a)) := by
  obtain ⟨C,_,hc⟩ := hw (t-s) (sub_pos.mpr hst) 4 (by norm_num) 4 (by norm_num)
  have h := (hc Q.a hq.1 _ (Tested.speed hq.2.2.1) s t
    ⟨sub_pos.mpr hst,le_rfl⟩).1 (Q.z E s)
  rw [ENNReal.ofReal_ofNat] at h
  have hz := Tested.z_memLp hE hq hs
  rw [memLp_iff_eLpNorm_of_pos (by norm_num)]
  exact (h hz (hq.2.2.2.2.2.1 s hs)).1.trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hz.eLpNorm_lt_top)

private theorem pairing_sub {v w : Field} (hv : MemLp v 4 (dx Ω))
    (hw : MemLp w 4 (dx Ω)) (hg : SmoothTest Ω g) :
    pairing Ω (v - w) g = pairing Ω v g - pairing Ω w g := by
  have hgm : MemLp g (4/3) (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have := Tested.conjugate
  simp only [pairing, Pi.sub_apply, inner_sub_left]
  exact integral_sub (Tested.integrable_inner hv hgm) (Tested.integrable_inner hw hgm)

/-- Bound the actual difference in (9) using the smooth-test identity
of Solution and the integrated operator estimates. -/
theorem Bounds.mild (b : Bounds K T k r) (hK : IsCompact K)
    (hw : Window K T) (hr : 4 ≤ r) (hE : Lift E) (hq : Q.Solution K T E)
    (ht : t ∈ Q.I) (hst : t-s ∈ Ioc 0 k) :
    eLpNorm (Q.z E t - T.forward Q.a Q.h t s (Q.z E s)) (ENNReal.ofReal r)
      (dx (exterior K Q.a)) ≤ b.constant E * (Q.Z K + ENNReal.ofReal Q.lam) := by
  let Ω := exterior K Q.a
  let W := T.forward Q.a Q.h t s (Q.z E s)
  let U : Flow := fun u => T.divergence Q.a Q.h t u (Q.F u) +
    T.projected Q.a Q.h t u (Weak.source Q E u)
  let V : Flow := fun u => T.projected Q.a Q.h t u (Q.lam • E)
  have ho : IsOpen Ω :=
    (hK.image (show Continuous (fun y : Plane => Q.a • y) by fun_prop)).isClosed.isOpen_compl
  have hs := Tested.earlier hq.2.2.1 ht (sub_pos.mp hst.1)
  have hz := Tested.z_memLp hE hq ht
  have hW := forward_four hw hE hq hs (sub_pos.mp hst.1)
  have hc := b.constant_lt_top hE
  have hZ := hq.2.2.2.2.2.2.2.1
  apply norm_le_of_smooth ho (hz.sub hW) hr (by finiteness)
  intro g hg
  have he : pairing Ω (Q.z E t) g = pairing Ω W g +
      (∫ u in Ioo s t, pairing Ω (U u) g) + ∫ u in Ioo s t, pairing Ω (V u) g ∂Q.h.measure :=
    (hq.2.2.2.2.2.2.2.2 s hs t ht (sub_pos.mp hst.1) g hg).2.2
  rw [pairing_sub hz hW hg, he, add_assoc, add_sub_cancel_left]
  refine (eNorm_add_le _ _).trans ((add_le_add
    (time_pairing hr hg U (volume.restrict (Ioo s t)))
    (time_pairing hr hg V (Q.h.measure.restrict (Ioo s t)))).trans ?_)
  rw [← add_mul]
  exact mul_le_mul_left (b.integrated hr hE hq ht hst) _

/-- The estimate stated immediately before Lemma 5. Any finite real r ≥ 4
works, in particular the full interval [4,8]. -/
theorem integral_estimate (hK : IsCompact K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Projected K T P)
    (hk : 0 < k) (hr : 4 ≤ r) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Q : Trajectory, Q.Solution K T E → ∀ t ∈ Q.I,
      ∀ s, t-s ∈ Ioc 0 k →
      eLpNorm (Q.z E t - T.forward Q.a Q.h t s (Q.z E s)) (ENNReal.ofReal r)
        (dx (exterior K Q.a)) ≤ C * (Q.Z K + ENNReal.ofReal Q.lam) := by
  obtain ⟨b⟩ := bounds hw hp hid hk hr
  exact ⟨b.constant E, b.constant_lt_top hE, fun _ hq _ ht _ hst =>
    b.mild hK hw hr hE hq ht hst⟩

end Finn.Smoothing
