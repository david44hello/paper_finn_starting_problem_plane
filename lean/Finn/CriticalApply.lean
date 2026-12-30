-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.CriticalTimeSpec
public import Finn.LateRestart

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.CriticalApply

/-! Section 6. Apply the critical scalar inequality directly to the energy
perturbation. Only the starting slice needs a pointwise L⁴ hypothesis. -/

/-- The tested variation-of-constants part of the late restart input. -/
def Input (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ E, Lift E → ∀ h, Start h →
    ∀ U, Steady (exterior K a) U → ∀ v, WeakSolution (exterior K a) E h 0 v →
    UniformLimit (exterior K a) v U →
    ∀ f, Datum (exterior K a) f → ∀ u, WeakSolution (exterior K a) E h f u →
      RestartNorm.Mild K T a h v (u-v)

variable {K Ω : Set Plane} {T : Evolution} {a s b : ℝ} {h : Speed} {v w : Flow}

def norm4 (Ω : Set Plane) (w : Flow) (t : ℝ) : ℝ≥0∞ := eLpNorm (w t) 4 (dx Ω)

/-- Tonelli and the energy-class Ladyzhenskaya estimate on a larger
cylinder give both scalar hypotheses, including on a degenerate window. -/
theorem four_data (hΩ : MeasurableSet Ω) (hz : ∀ t > 0, EnergyClass Ω w t)
    (hs : 0 ≤ s) (hb : s ≤ b) :
    AEMeasurable (norm4 Ω w) (volume.restrict (Ioo s b)) ∧
    (∫⁻ t in Ioo s b, norm4 Ω w t ^ 4) < ⊤ := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have h4 := EnergyUnique.energy_memLp_four hΩ (hz (b+1) (by linarith))
  have hm := h4.aestronglyMeasurable
  have hsub : Ioo s b ⊆ Ioo 0 (b+1) := Ioo_subset_Ioo hs (by linarith)
  have hmeas : AEMeasurable (fun t => (∫⁻ y, ‖w t y‖ₑ ^ 4 ∂dx Ω) ^ (1/4 : ℝ))
      (volume.restrict (Ioo 0 (b+1))) :=
    (hm.eNorm.pow_const (4 : ℕ)).lintegral_prod_right'.pow_const _
  constructor
  · refine (hmeas.mono_measure (Measure.restrict_mono hsub le_rfl)).congr ?_
    filter_upwards [ae_mono (Measure.restrict_mono hsub le_rfl) hm.prodMk_left] with t ht
    have he := eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (4 : ℝ≥0∞) ≠ 0)
      (by norm_num) ht
    simpa [norm4, Function.uncurry] using he.symm
  · refine (lintegral_mono_set hsub).trans_lt ?_
    have he := EnergyUnique.norm_four_pow hm
    rw [lintegral_prod _ (hm.eNorm.pow_const (4 : ℕ))] at he
    refine lt_of_eq_of_lt ?_ (ENNReal.pow_lt_top (n := 4) h4.eLpNorm_lt_top)
    rw [he]
    exact lintegral_congr_ae (hm.prodMk_left.mono fun _ ht => EnergyUnique.norm_four_pow ht)

/-- The tested equation gives a pointwise Volterra inequality at every
terminal time. The spatial products are estimated only on good time slices
inside the integral, with their actual L⁴ norms. -/
theorem scalar_bound (hK : Body K) (hw : Window K T)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hv : ∃ U : ℝ, ∀ᶠ r in atTop, eLpNorm (v r) ⊤ (dx (exterior K a)) ≤ ENNReal.ofReal U)
    (hc : WeakContinuous (exterior K a) w)
    (hsol : ∀ r ≥ 0, Solenoidal (exterior K a) (w r))
    (hz : ∀ t > 0, EnergyClass (exterior K a) w t)
    (hm : RestartNorm.Mild K T a h v w) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ s in atTop, norm4 (exterior K a) w s < ⊤ →
      ∀ t : ℝ, t-s ∈ Ioc 0 1 →
        norm4 (exterior K a) w t ≤ ENNReal.ofReal B * norm4 (exterior K a) w s +
          ∫⁻ r in Ioo s t,
            ENNReal.ofReal (B * (t-r) ^ (-(1/2 : ℝ))) * norm4 (exterior K a) w r +
            ENNReal.ofReal (B * (t-r) ^ (-(3/4 : ℝ))) * norm4 (exterior K a) w r ^ 2 := by
  let Ω := exterior K a
  have ho : IsOpen Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  obtain ⟨A,hA,hlin⟩ := hw 1 one_pos 4 (by norm_num) 4 (by norm_num)
  obtain ⟨D,_,hquad⟩ := hw 1 one_pos 2 (by norm_num) 4 (by norm_num)
  simp only [ENNReal.ofReal_ofNat] at hlin hquad
  obtain ⟨U,hU⟩ := hv
  obtain ⟨s₀,hs₀⟩ := eventually_atTop.1 hU
  obtain ⟨B,hB,hBA,hBU,hBD⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    ((eventually_ge_atTop A).and ((eventually_ge_atTop (A * (2*U))).and
      (eventually_ge_atTop D)))).exists
  refine ⟨B,hB,?_⟩
  filter_upwards [eventually_ge_atTop (0 : ℝ), eventually_ge_atTop s₀,hm] with s hs hs' hms
  intro hstart t hst
  have hlt := sub_pos.mp hst.1
  have ht := hs.trans_lt hlt
  have hws : MemLp (w s) 4 (dx Ω) := (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr hstart
  have hinit := ((hlin a ha h hh s t hst).1 _ hws (hsol s hs)).1
  have hzero : decay (t-s) 4 4 0 = 1 := by norm_num [decay, ENNReal.toReal_inv]
  rw [hzero, mul_one] at hinit
  have hslices : ∀ᵐ r ∂volume.restrict (Ioo s t), MemLp (w r) 4 (dx Ω) :=
    ae_mono (Measure.restrict_mono (Ioo_subset_Ioo_left hs) le_rfl)
      (Fourth.slice_data ho.measurableSet (hz t ht)).1
  have := Tested.conjugate
  unfold norm4
  apply RestartNorm.norm_le_of_smooth (p := 4/3) ho (hc.1 t ht.le)
    (by rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]; norm_num)
  intro g hg
  have heq := (hms t hst g hg).2
  dsimp only at heq
  rw [heq, add_mul]
  refine eNorm_sub_le.trans (add_le_add
    ((RestartNorm.pairing_le (q := 4) (p := 4/3) Ω _ g).trans
      (mul_le_mul_left (hinit.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hBA) _)) _)) ?_)
  have hgm : MemLp g (4/3) (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  rw [← lintegral_mul_const' _ _ hgm.eLpNorm_lt_top.ne]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo,hslices] with r hr hwr
  have hlag : t-r ∈ Ioc 0 1 :=
    ⟨sub_pos.mpr hr.2, (sub_le_sub_left hr.1.le t).trans hst.2⟩
  refine (RestartNorm.pairing_le (q := 4) (p := 4/3) Ω _ g).trans
    (mul_le_mul_left ((eLpNorm_add_le (by norm_num)).trans (add_le_add ?_ ?_)) _)
  · have hvr := hs₀ r (hs'.trans hr.1.le)
    have hvm : MemLp (v r) ⊤ (dx Ω) :=
      (memLp_iff_eLpNorm_of_pos (by simp)).mpr (hvr.trans_lt ENNReal.ofReal_lt_top)
    obtain ⟨hF,hsize⟩ := RestartNorm.cross_bound (by norm_num) hvm hwr
    have hcross := (hlin a ha h hh r t hlag).2 (by norm_num) _ hF
    rw [show decay (t-r) 4 4 (1/2) = (t-r) ^ (-(1/2 : ℝ)) by
      norm_num [decay, ENNReal.toReal_inv]] at hcross
    refine hcross.trans (RestartNorm.absorb hA.le (Real.rpow_nonneg hlag.1.le _)
      hBU (hsize.trans ?_))
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), ENNReal.ofReal_ofNat]
    exact mul_le_mul_left (mul_le_mul_right hvr _) _
  · have := EnergyUnique.four_four
    obtain ⟨hF,hsize⟩ := RestartNorm.tensor_bound (d := 2) hwr hwr
    have hself := (hquad a ha h hh r t hlag).2 le_rfl _ hF
    rw [show decay (t-r) 2 4 (1/2) = (t-r) ^ (-(3/4 : ℝ)) by
      norm_num [decay, ENNReal.toReal_inv]] at hself
    exact hself.trans (RestartNorm.enlarge (Real.rpow_nonneg hlag.1.le _) hBD
      (by rw [sq]; exact hsize))

/-- Iterate a short-window estimate without taking real parts of any
time slices. The admissible initial size is decreased at each step. -/
theorem iterate {f : ℝ → ℝ≥0∞} {δ η C : ℝ} (hδ : 0 < δ) (hη : 0 < η) (hC : 1 ≤ C)
    (hstep : ∀ s ≥ b, f s ≤ ENNReal.ofReal η →
      ∀ t ∈ Icc s (s+δ), f t ≤ ENNReal.ofReal C * f s) :
    ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ s ≥ b, f s ≤ ENNReal.ofReal ε →
      ∀ t ∈ Icc s (s+1), f t ≤ ENNReal.ofReal A * f s := by
  have hC₀ := zero_lt_one.trans_le hC
  have hiter (n : ℕ) : ∃ ε A : ℝ, 0 < ε ∧ 1 ≤ A ∧ ∀ s ≥ b, f s ≤ ENNReal.ofReal ε →
      ∀ t ∈ Icc s (s+n*δ), f t ≤ ENNReal.ofReal A * f s := by
    induction n with
    | zero =>
      refine ⟨η,1,hη,le_rfl,?_⟩
      intro s _ _ t ht
      have heq : t = s := le_antisymm (by simpa using ht.2) ht.1
      simp [heq]
    | succ n ih =>
      obtain ⟨ε,A,hε,hA,hprev⟩ := ih
      refine ⟨min η (ε/C),A*C,lt_min hη (div_pos hε hC₀),one_le_mul_of_one_le_of_one_le hA hC,?_⟩
      intro s hs hsmall t ht
      let u := min t (s+δ)
      have hu : u ∈ Icc s (s+δ) :=
        ⟨le_min ht.1 (le_add_of_nonneg_right hδ.le),min_le_right _ _⟩
      have hfu := hstep s hs (hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_left _ _))) u hu
      have huε : f u ≤ ENNReal.ofReal ε := by
        refine hfu.trans ((mul_le_mul_right
          (hsmall.trans (ENNReal.ofReal_le_ofReal (min_le_right _ _))) _).trans_eq ?_)
        rw [← ENNReal.ofReal_mul hC₀.le, mul_div_cancel₀ _ hC₀.ne']
      have hut : t ∈ Icc u (u+n*δ) := by
        refine ⟨min_le_left _ _,?_⟩
        unfold u
        rcases le_total t (s+δ) with hl | hr
        · rw [min_eq_left hl]
          exact le_add_of_nonneg_right (by positivity)
        · rw [min_eq_right hr]
          have h := ht.2
          rw [Nat.cast_succ, add_mul, one_mul] at h
          linarith
      rw [ENNReal.ofReal_mul (zero_le_one.trans hA), mul_assoc]
      exact (hprev u (hs.trans hu.1) huε t hut).trans (mul_le_mul_right hfu _)
  obtain ⟨N,hN⟩ := exists_nat_gt (1/δ)
  have hcover := ((div_lt_iff₀ hδ).mp hN).le
  obtain ⟨ε,A,hε,hA,hunit⟩ := hiter N
  refine ⟨ε,A,hε,hA,?_⟩
  intro s hs hsmall t ht
  exact hunit s hs hsmall t ⟨ht.1,ht.2.trans (by linarith)⟩

/-- The two long-window gains need just the small-data unit bound.
The cutoff below one excludes the sentinel value of `fourth` on a bad
starting slice before any use of `toReal`. -/
theorem smoothing (hw : RestartNorm.Estimates Ω w) {ε A : ℝ} (hε : 0 < ε) (hA : 1 ≤ A)
    (hunit : ∀ s ≥ b, norm4 Ω w s ≤ ENNReal.ofReal ε →
      ∀ t ∈ Icc s (s+1), norm4 Ω w t ≤ ENNReal.ofReal A * norm4 Ω w s) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ Restart.LocalSmoothing ENNReal.ofReal
      (fourth Ω w) (fun t => eLpNorm (w t) ⊤ (dx Ω)) δ C := by
  obtain ⟨B,hB,t₀,hwin⟩ := hw
  let δ := min (ε^4) (1/2)
  let C := max A (16*B)
  have hC : 0 < C := (zero_lt_one.trans_le hA).trans_le (le_max_left _ _)
  have hδ : δ < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  refine ⟨δ,C,lt_min (by positivity) (by norm_num),hδ,hC,?_⟩
  have hlarge : RestartIteration.Larger := @GainLarge.gain_large
  filter_upwards [eventually_ge_atTop (max b t₀ + 1)] with t ht
  rintro s ⟨h₁,h₂⟩ _ hsmall
  obtain ⟨hs,hs₀⟩ := max_le_iff.mp (show max b t₀ ≤ s by linarith)
  have hne : norm4 Ω w s ≠ ⊤ := by
    intro htop
    rw [fourth, ← norm4, ite_eq_left htop] at hsmall
    exact hδ.not_ge hsmall
  let x := (norm4 Ω w s).toReal
  have hfour : fourth Ω w s = x ^ 4 := by
    rw [fourth, ← norm4, ite_eq_right hne]
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have hsε : norm4 Ω w s ≤ ENNReal.ofReal ε := by
    apply (ENNReal.le_ofReal_iff_toReal_le hne hε.le).mpr
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) hε.le
    exact hfour.ge.trans (hsmall.trans (min_le_left _ _))
  let M := A*x
  let N := 16*B*(M+M^2)
  have hA₀ := zero_le_one.trans hA
  have hB₀ := zero_le_one.trans hB
  have hm : 0 ≤ M := mul_nonneg hA₀ hx
  have hn : 0 ≤ N := by unfold N; positivity
  refine ⟨M,N,hm,hn,?_,mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity),?_⟩
  · rw [hfour, ← Real.rpow_natCast_mul hx]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) hx
  · have h8 : ∀ r ∈ Ico (s+1/4) t, eLpNorm (w r) 8 (dx Ω) ≤ ENNReal.ofReal N := by
      rintro r ⟨hr,hr'⟩
      refine RestartIteration.gain hB hwin hlarge hs₀ ⟨by linarith,by linarith⟩
        (Or.inl ⟨rfl,rfl⟩) hm ?_
      intro z hz
      unfold M x
      rw [ENNReal.ofReal_mul hA₀, ENNReal.ofReal_toReal hne]
      exact hunit s hs hsε z ⟨hz.1,by linarith [hz.2]⟩
    exact (RestartIteration.gain hB hwin hlarge (by linarith : t₀ ≤ s+1/4)
      ⟨by linarith,by linarith⟩ (Or.inr ⟨rfl,rfl⟩) hn h8).trans
      (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)))

/-- Apply critical time control repeatedly to the original perturbation,
then use the L⁴ to L⁸ and L⁸ to L∞ estimates on separated windows. -/
theorem restart (hK : Body K) (hw : Window K T) (hctrl : CriticalTime.Control)
    (ha : a ∈ Ioc (0 : ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hv : ∃ U : ℝ, ∀ᶠ r in atTop, eLpNorm (v r) ⊤ (dx (exterior K a)) ≤ ENNReal.ofReal U)
    (hc : WeakContinuous (exterior K a) w)
    (hsol : ∀ r ≥ 0, Solenoidal (exterior K a) (w r))
    (hz : ∀ t > 0, EnergyClass (exterior K a) w t)
    (hm : RestartNorm.Mild K T a h v w) :
    ∃ δ C : ℝ, 0 < δ ∧ δ < 1 ∧ 0 < C ∧ Restart.LocalSmoothing ENNReal.ofReal
      (fourth (exterior K a) w) (fun t => eLpNorm (w t) ⊤ (dx (exterior K a))) δ C := by
  obtain ⟨B,hB,hscalar⟩ := scalar_bound hK hw ha hh hv hc hsol hz hm
  obtain ⟨δ,η,C,hδ,hδ₁,hη,hC,hshort⟩ := hctrl B hB
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((eventually_ge_atTop (0 : ℝ)).and hscalar)
  have hstep : ∀ s ≥ b, norm4 (exterior K a) w s ≤ ENNReal.ofReal η →
      ∀ t ∈ Icc s (s+δ), norm4 (exterior K a) w t ≤
        ENNReal.ofReal C * norm4 (exterior K a) w s := by
    intro s hs hsmall
    obtain ⟨hs₀,hineq⟩ := hb s hs
    have hle : s ≤ s+δ := le_add_of_nonneg_right hδ.le
    obtain ⟨hmeas,hfin⟩ := four_data (Tested.measurable_exterior hK a) hz hs₀ hle
    refine hshort s (s+δ) hle (by linarith) _ hmeas hfin hsmall ?_
    rintro t ⟨ht,ht'⟩
    exact hineq (hsmall.trans_lt ENNReal.ofReal_lt_top) t ⟨sub_pos.mpr ht,by linarith⟩
  obtain ⟨_,_,hε,hA,hunit⟩ := iterate hδ hη hC hstep
  exact smoothing (RestartNorm.estimates hK.2.2.1 hw ha hh hv hc hsol hm) hε hA hunit

/-- Section 6 local smoothing from the mild formula and scalar control.
The difference of the two weak solutions supplies all the energy data. -/
theorem localRestart (hK : Body K) (hw : Window K T) (hctrl : CriticalTime.Control)
    (hr : Input K T) : PerturbationApply.LocalRestart K := by
  intro a ha E hE h hh U hU v hv hlim f hf u hu
  have hΩ := Tested.measurable_exterior hK a
  have hd := fun t ht => EnergyUnique.two_data_valid hΩ ha hE hh hu hv hf (T := t) ht
  have hs : ∀ t ≥ 0, Solenoidal (exterior K a) ((u-v) t) := by
    intro t ht
    exact (hd (t+1) (by linarith)).2.2.2.2.2.2.2.1 t ⟨ht,by linarith⟩
  have hz : ∀ t > 0, EnergyClass (exterior K a) (u-v) t :=
    fun t ht => (hd t ht).2.2.2.2.2.1
  have hspeed : MeasurableSpeed h := ⟨hh.1.measurable, ShiftDrift.start_range hh⟩
  exact restart hK hw hctrl ha hspeed (LateRestart.late_bound hK hU hlim)
    (EnergyUnique.continuous_sub hu.1 hv.1) hs hz (hr a ha E hE h hh U hU v hv hlim f hf u hu)

end Finn.CriticalApply
