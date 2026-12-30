-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ExtensionHeat
public import Finn.RestartNormDual
public import Finn.SmoothingIntegral

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.RestBound

/-! Section 5. For the start from rest, recover the bounded-time L⁴ estimate
before imposing the L⁴ condition in Trajectory.Solution. The terminal slice
is known in L² and the initial lifted field vanishes. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {E g : Field} {Q : Trajectory} {k t : ℝ}

private theorem tested_integral (hg : SmoothTest Ω g) (U : Flow) (μ : Measure ℝ) :
    ‖∫ u, pairing Ω (U u) g ∂μ‖ₑ ≤
      (∫⁻ u, eLpNorm (U u) 4 (dx Ω) ∂μ) * eLpNorm g (4/3) (dx Ω) := by
  have hm : MemLp g (4/3) (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have := Tested.conjugate
  rw [← lintegral_mul_const' _ _ hm.eLpNorm_lt_top.ne]
  exact (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun u =>
    RestartNorm.pairing_le (q := 4) (p := 4/3) Ω (U u) g)

/-- Integrate the L³ to L⁴ stress estimate. Joint measurability of the
stress is only needed to get tensor membership for almost every time. -/
private theorem stress_bound (hw : Window K T) (hk : 0 < k) :
    ∃ B : ℝ≥0∞, B < ⊤ ∧ ∀ Q : Trajectory, Q.a ∈ Ioc (0:ℝ) (1/4) → Q.Admissible →
      Q.Z K < ⊤ →
      AEStronglyMeasurable (Function.uncurry Q.F) (volume.prod (dx (exterior K Q.a))) →
      ∀ t ∈ Q.I, t - 0 ∈ Ioc 0 k →
      (∫⁻ u in Ioo 0 t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u))
        4 (dx (exterior K Q.a))) ≤ B * Q.Z K := by
  obtain ⟨C,hC,hwin⟩ := hw k hk 3 (by norm_num) 4 (by norm_num)
  refine ⟨Smoothing.gain k 4 * (ENNReal.ofReal C * 4), by unfold Smoothing.gain; finiteness, ?_⟩
  intro Q ha had hZ hm t ht hlag
  let Ω := exterior K Q.a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hb : ∀ᵐ u ∂volume.restrict (Ioo 0 t),
      eLpNorm (T.divergence Q.a Q.h t u (Q.F u)) 4 (dx Ω) ≤
        ENNReal.ofReal ((t-u) ^ Smoothing.exponent 4) * (ENNReal.ofReal C * 4 * Q.Z K) := by
    filter_upwards [ae_restrict_of_ae hm.prodMk_left, ae_restrict_mem measurableSet_Ioo]
      with u hmu hu
    have hz := (Smoothing.tensorNorm_three Ω (Q.F u)).trans (mul_le_mul_right
      (le_biSup (fun r => sizeZ Ω (Q.F r)) (Tested.earlier had ht hu.2)) 4)
    have hF : MemLp (Q.F u) 3 (dx Ω) := by
      rw [memLp_iff_eLpNorm_of_pos (by norm_num)]
      exact (eLpNorm_mono_ae_real hmu (g := fun y => matrixSize (Q.F u y))
        (ae_of_all _ fun y => Extension.norm_le_matrixSize (Q.F u y))).trans_lt
          (hz.trans_lt (by change 4 * Q.Z K < ⊤; finiteness))
    have h := (hwin Q.a ha _ (Tested.speed had) u t (Smoothing.lag hlag hu)).2
      (by norm_num) (Q.F u)
    rw [ENNReal.ofReal_ofNat] at h
    refine (h hF).trans ((mul_le_mul_right hz _).trans_eq ?_)
    rw [ENNReal.ofReal_mul hC.le, decay, ENNReal.toReal_inv, ENNReal.toReal_ofNat, ← one_div,
      ← mul_assoc, mul_comm (ENNReal.ofReal C)]
    unfold Smoothing.exponent Trajectory.Z
    ac_rfl
  refine (lintegral_mono_ae hb).trans ?_
  rw [lintegral_mul_const' _ _ (by finiteness), Smoothing.stress_integral (by norm_num)
    (sub_pos.mp hlag.1), mul_assoc (Smoothing.gain k 4)]
  have he : 0 < Smoothing.exponent 4 + 1 := by norm_num [Smoothing.exponent]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_right
    (Real.rpow_le_rpow hlag.1.le hlag.2 he.le) he.le)) _

/-- The projected operator acts on the two lift sources, both in L² ∩ L⁴. -/
private theorem projected_bound (hw : Window K T) (hp : Window.Helmholtz K P)
    (hid : Smoothing.Projected K T P) (hk : 0 < k) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ Q : Trajectory, Q.a ∈ Ioc (0:ℝ) (1/4) → Q.Admissible →
      ∀ s t, t-s ∈ Ioc 0 k → ∀ f : Field, MemLp f 2 volume → MemLp f 4 volume →
      eLpNorm (T.projected Q.a Q.h t s f) 4 (dx (exterior K Q.a)) ≤
        D * eLpNorm f 4 volume := by
  obtain ⟨C,_,hwin⟩ := hw k hk 4 (by norm_num) (ENNReal.ofReal 4) le_rfl
  obtain ⟨L,_,hproj⟩ := hp 4 (by norm_num)
  refine ⟨ENNReal.ofReal C * ENNReal.ofReal L, by finiteness, ?_⟩
  intro Q ha had s t hst f h₂ h₄
  rw [ENNReal.ofReal_ofNat] at hproj
  obtain ⟨hm,hs,hb⟩ := hproj Q.a ha f (h₄.restrict _)
  have h := (hwin Q.a ha _ (Tested.speed had) s t hst).1 (P Q.a f)
  simp only [Window.decay_diagonal (by norm_num : (0:ℝ) < 4), mul_one] at h
  rw [ENNReal.ofReal_ofNat] at h
  rw [eLpNorm_congr_ae (hid Q.a ha _ (Tested.speed had) s t (sub_pos.mp hst.1)
    f (h₂.restrict _)), mul_assoc]
  exact (h hm hs).1.trans (mul_le_mul_right
    (hb.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) _)) _)

private theorem smul_bound (hl : 0 ≤ Q.lam) {c : ℝ} (hc : c ∈ Icc (0:ℝ) 1)
    (f : Field) :
    eLpNorm ((Q.lam * c) • f) 4 volume ≤ eLpNorm f 4 volume * ENNReal.ofReal Q.lam := by
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal (mul_nonneg hl hc.1), mul_comm]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hl hc.2)) _

private theorem source_bound (hl : 0 ≤ Q.lam) (had : Q.Admissible) (u : ℝ) :
    eLpNorm (Weak.source Q E u) 4 volume ≤
      Smoothing.derivatives E 4 * ENNReal.ofReal Q.lam := by
  have hh := Weak.drive_bounds had u
  have hs : Q.h u ^ 2 ∈ Icc (0:ℝ) 1 := ⟨sq_nonneg _, pow_le_one₀ hh.1 hh.2⟩
  rw [Smoothing.derivatives, add_mul]
  exact (eLpNorm_sub_le (by norm_num)).trans
    (add_le_add (smul_bound hl hs _) (smul_bound hl hh _))

/-- The window estimate forces the propagated zero datum to vanish, even
though no linearity of the forward operator is assumed. -/
private theorem forward_zero (hw : Window K T) (ha : Q.a ∈ Ioc (0:ℝ) (1/4))
    (had : Q.Admissible) (ht : 0 < t) :
    T.forward Q.a Q.h t 0 0 =ᵐ[dx (exterior K Q.a)] 0 := by
  obtain ⟨C,_,hwin⟩ := hw t ht 4 (by norm_num) 4 (by norm_num)
  have hs : Solenoidal (exterior K Q.a) 0 := by
    intro φ _
    simp
  have h := ((hwin Q.a ha _ (Tested.speed had) 0 t (by simp [ht])).1 0
    (MemLp.zero) hs).1
  rw [eLpNorm_zero, mul_zero] at h
  exact (eLpNorm_eq_zero_iff (by norm_num : (4:ℝ≥0∞) ≠ 0)).mp (le_bot_iff.mp h)

/-- Duhamel from zero, in duality. The two time integrals are taken
against Lebesgue measure and the drive measure respectively. -/
private theorem lifted_four (hK : Body K) (hE : Lift E) (hw : Window K T)
    (ha : Q.a ∈ Ioc (0:ℝ) (1/4)) (had : Q.Admissible)
    (hzero : Q.z E 0 = 0) (hv : WeakContinuous (exterior K Q.a) Q.v)
    (hd : Q.Duhamel K T E) (ht : 0 < t) (hti : t ∈ Q.I) :
    eLpNorm (Q.z E t) 4 (dx (exterior K Q.a)) ≤
      (∫⁻ u in Ioo 0 t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u) +
        T.projected Q.a Q.h t u (Weak.source Q E u)) 4 (dx (exterior K Q.a))) +
      (∫⁻ u in Ioo 0 t, eLpNorm (T.projected Q.a Q.h t u (Q.lam • E))
        4 (dx (exterior K Q.a)) ∂Q.h.measure) := by
  let Ω := exterior K Q.a
  let U : Flow := fun u => T.divergence Q.a Q.h t u (Q.F u) +
    T.projected Q.a Q.h t u (Weak.source Q E u)
  let V : Flow := fun u => T.projected Q.a Q.h t u (Q.lam • E)
  have ho : IsOpen Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => Q.a • y) by
      fun_prop)).isClosed.isOpen_compl
  have hz : MemLp (Q.z E t) 2 (dx Ω) :=
    (hv.1 t ht.le).add (((Tested.lift_memLp hE).restrict _).const_smul _)
  have := Tested.conjugate
  apply RestartNorm.norm_le_of_smooth (p := 4/3) ho hz
    (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
  intro g hg
  have hinit : pairing Ω (T.forward Q.a Q.h t 0 (Q.z E 0)) g = 0 := by
    rw [hzero]
    apply integral_eq_zero_of_ae
    filter_upwards [forward_zero hw ha had ht] with y hy
    simp [hy]
  have he : pairing Ω (Q.z E t) g = pairing Ω (T.forward Q.a Q.h t 0 (Q.z E 0)) g +
      (∫ u in Ioo 0 t, pairing Ω (U u) g) + ∫ u in Ioo 0 t, pairing Ω (V u) g ∂Q.h.measure :=
    (hd 0 (Tested.earlier had hti ht) t hti ht g hg).2.2
  rw [he, hinit, zero_add, add_mul]
  exact (eNorm_add_le _ _).trans (add_le_add
    (tested_integral hg U (volume.restrict (Ioo 0 t)))
    (tested_integral hg V (Q.h.measure.restrict (Ioo 0 t))))

/-- A common bound up to and including time k. Its coefficient is independent
of the scale, the drive and the trajectory. -/
theorem local_four_le (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Smoothing.Projected K T P) (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ Q : Trajectory, Q.a ∈ Ioc (0:ℝ) (1/4) → 0 ≤ Q.lam →
      Q.I = univ → Start Q.h → (∀ t ≤ 0, Q.v t = 0 ∧ Q.F t = 0) → Q.Z K < ⊤ →
      AEStronglyMeasurable (Function.uncurry Q.F) (volume.prod (dx (exterior K Q.a))) →
      WeakContinuous (exterior K Q.a) Q.v → Q.Duhamel K T E → ∀ t ≤ k,
      eLpNorm (Q.v t) 4 (dx (exterior K Q.a)) ≤ C * (Q.Z K + ENNReal.ofReal Q.lam) := by
  obtain ⟨B,hB,hstress⟩ := stress_bound hw hk
  obtain ⟨D,hD,hproj⟩ := projected_bound hw hp hid hk
  let L := eLpNorm E 4 volume
  let S := Smoothing.derivatives E 4
  have hL : L < ⊤ := (Tested.lift_memLp hE).eLpNorm_lt_top
  have hS : S < ⊤ := ENNReal.add_lt_top.mpr
    ⟨(Tested.dx_memLp hE).eLpNorm_lt_top, (Tested.lap_memLp hE).eLpNorm_lt_top⟩
  refine ⟨B + D * S * ENNReal.ofReal k + D * L + L, by finiteness, ?_⟩
  intro Q ha hl hI hh hrest hZ hm hv hd t htk
  rcases le_or_gt t 0 with ht | ht
  · rw [(hrest t ht).1, eLpNorm_zero]
    exact bot_le
  have had : Q.Admissible :=
    ⟨Or.inl hI, Or.inr ⟨0, by simpa using hh, fun u hu => hrest u hu.2⟩⟩
  have hzero : Q.z E 0 = 0 := by
    simp [Trajectory.z, (hrest 0 le_rfl).1, hh.2.2.1 0 le_rfl]
  have hti : t ∈ Q.I := by simp [hI]
  have hlag : t - 0 ∈ Ioc 0 k := by rw [sub_zero]; exact ⟨ht,htk⟩
  let Ω := exterior K Q.a
  let l := ENNReal.ofReal Q.lam
  have hdt : (∫⁻ u in Ioo 0 t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u) +
      T.projected Q.a Q.h t u (Weak.source Q E u)) 4 (dx Ω)) ≤
      B * Q.Z K + D * S * ENNReal.ofReal k * l := by
    have h : (∫⁻ u in Ioo 0 t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u) +
        T.projected Q.a Q.h t u (Weak.source Q E u)) 4 (dx Ω)) ≤
        ∫⁻ u in Ioo 0 t, eLpNorm (T.divergence Q.a Q.h t u (Q.F u)) 4 (dx Ω) +
          D * (S * l) := by
      refine setLIntegral_mono' measurableSet_Ioo fun u hu => ?_
      refine (eLpNorm_add_le (by norm_num)).trans (add_le_add le_rfl ?_)
      exact (hproj Q ha had u t (Smoothing.lag hlag hu) _ (Tested.source_memLp hE Q u)
        (Tested.source_memLp hE Q u)).trans (mul_le_mul_right (source_bound hl had u) _)
    rw [lintegral_add_right _ measurable_const, setLIntegral_const, Real.volume_Ioo,
      ← mul_assoc D, mul_right_comm _ l] at h
    exact h.trans (add_le_add (hstress Q ha had hZ hm t hti hlag)
      (mul_le_mul_left (mul_le_mul_right (ENNReal.ofReal_le_ofReal hlag.2) _) _))
  have hdh : (∫⁻ u in Ioo 0 t, eLpNorm (T.projected Q.a Q.h t u (Q.lam • E))
      4 (dx Ω) ∂Q.h.measure) ≤ D * L * l := by
    refine (setLIntegral_mono' measurableSet_Ioo (g := fun _ => D * L * l) ?_).trans ?_
    · intro u hu
      refine (hproj Q ha had u t (Smoothing.lag hlag hu) _ ((Tested.lift_memLp hE).const_smul _)
        ((Tested.lift_memLp hE).const_smul _)).trans_eq ?_
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hl, mul_comm (ENNReal.ofReal Q.lam), mul_assoc]
    · rw [setLIntegral_const]
      exact mul_le_of_le_one_right' (Smoothing.drive_mass had 0 t)
  have hz := (lifted_four hK hE hw ha had hzero hv hd ht hti).trans (add_le_add hdt hdh)
  have hlift : eLpNorm ((Q.lam * Q.h t) • E) 4 (dx Ω) ≤ L * l :=
    (eLpNorm_mono_measure _ Measure.restrict_le_self).trans
      (smul_bound hl (Weak.drive_bounds had t) E)
  have he : Q.v t = Q.z E t - (Q.lam * Q.h t) • E := (add_sub_cancel_right _ _).symm
  rw [he, add_mul, add_mul, add_mul]
  refine (eLpNorm_sub_le (by norm_num)).trans ((add_le_add hz hlift).trans ?_)
  exact add_le_add (add_le_add (add_le_add (mul_le_mul_right le_self_add _)
    (mul_le_mul_right le_add_self _)) (mul_le_mul_right le_add_self _))
      (mul_le_mul_right le_add_self _)

/-- The L⁴ supremum needed to apply the linear estimate on each half-line. -/
theorem local_four {K : Set Plane} {T : Evolution} {P : Window.Projection}
    {E : Field} {Q : Trajectory} (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Smoothing.Projected K T P)
    (ha : Q.a ∈ Ioc (0:ℝ) (1/4)) (hl : Q.lam ∈ Icc (0:ℝ) 1) (hI : Q.I = univ)
    (hh : Start Q.h) (hrest : ∀ t ≤ 0, Q.v t = 0 ∧ Q.F t = 0) (hZ : Q.Z K < ⊤)
    (hm : AEStronglyMeasurable (Function.uncurry Q.F) (volume.prod (dx (exterior K Q.a))))
    (hv : WeakContinuous (exterior K Q.a) Q.v) (hd : Q.Duhamel K T E) (k : ℝ) (hk : 0 < k) :
    (⨆ t ∈ Iio k, eLpNorm (Q.v t) 4 (dx (exterior K Q.a))) < ⊤ := by
  obtain ⟨C,hC,h⟩ := local_four_le hK hE hw hp hid k hk
  exact (iSup₂_le fun t ht => h Q ha hl.1 hI hh hrest hZ hm hv hd t (le_of_lt ht)).trans_lt
    (by finiteness)

end Finn.RestBound
