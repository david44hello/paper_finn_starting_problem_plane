-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StokesPrimary
public import Finn.StokesEight
public import Finn.EnergyUniqueLady

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesDerivative

open Window VolterraSpace FixedDomain ClassicalData EnergyUnique SpatialEmbedding

variable {Ω K : Set Plane} {u v f : Field} {t s k a : ℝ} {T : Evolution}

attribute [local instance] SpatialEmbedding.fact8

private theorem derivative (ho : IsOpen Ω) {w : Field} {L : ℝ} (hL : 0 ≤ L)
    (hc : ContinuousOn u Ω) (he : u =ᵐ[dx Ω] w)
    (hw' : ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, dist (w x) (w y) ≤ L * dist x y) :
    ∀ᵐ y ∂dx Ω, ‖Dx 0 u y‖ ≤ L := by
  have hw : LipschitzOnWith ⟨L,hL⟩ w Ω := LipschitzOnWith.of_dist_le_mul fun y hy z hz =>
    hw' y (subset_closure hy) z (subset_closure hz)
  have eq := Measure.eqOn_open_of_ae_eq he ho hc hw.continuousOn
  have hl : LipschitzOnWith ⟨L,hL⟩ u Ω := by
    apply LipschitzOnWith.of_dist_le_mul
    intro y hy z hz
    rw [eq hy,eq hz]
    exact hw.dist_le_mul y hy z hz
  filter_upwards [ae_restrict_mem ho.measurableSet] with y hy
  have hn : ‖axis 0‖ = 1 := by simp [axis,Prod.norm_def]
  refine ((fderiv ℝ u y).le_opNorm (axis 0)).trans ?_
  rw [hn, mul_one]
  exact norm_fderiv_le_of_lipschitzOn ℝ (ho.mem_nhds hy) hl

private theorem interpolate {M B : ℝ≥0∞} (hm : AEStronglyMeasurable u (dx Ω))
    (hM : M ≠ ⊤) (hi : ∀ᵐ y ∂dx Ω, ‖u y‖ₑ ≤ M) (hb : eLpNorm u 2 (dx Ω) ≤ B) :
    eLpNorm u 4 (dx Ω) ^ 2 ≤ M * B := by
  have h : (eLpNorm u 4 (dx Ω) ^ 2) ^ 2 ≤ (M * B) ^ 2 := by
    rw [← pow_mul,show 2*2 = 4 by decide,norm_four_pow hm,mul_pow]
    refine le_trans ?_ (mul_le_mul_right (pow_le_pow_left hb 2) (M ^ 2))
    rw [norm_two_sq hm, ← lintegral_const_mul' _ _ (ENNReal.pow_ne_top hM)]
    refine lintegral_mono_ae (hi.mono fun y hy => ?_)
    change ‖u y‖ₑ ^ 4 ≤ M ^ 2 * ‖u y‖ₑ ^ 2
    rw [show 4 = 2+2 by decide, pow_add]
    exact mul_le_mul_left (pow_le_pow_left hy 2) _
  exact (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp (by
    simpa only [ENNReal.rpow_two] using h)

private theorem powers {A B : ℝ} (ha : 0 < A) (hb : 0 < B) (ht : 0 < t) :
    ENNReal.ofReal (A * t ^ (-(1:ℝ))) * ENNReal.ofReal (B * t ^ (-(1/2:ℝ))) ≤
      ENNReal.ofReal ((A + B) * t ^ (-(3/4:ℝ))) ^ 2 := by
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_mul_mul_comm, ← Real.rpow_add ht, mul_pow, ← Real.rpow_mul_natCast ht.le]
  norm_num
  gcongr
  nlinarith [sq_nonneg (A-B)]

variable {S : FixedDomain.Semigroup} {P : Field → Field}

private theorem eight (H : Initial K S P) (hk : 0 < k) (ha : a ∈ Ioc (0:ℝ) (1/4)) :
    ∃ C : ℝ, 0 < C ∧ ∀ r ∈ Ioc 0 k, ∀ f, Good (exterior K a) 2 f →
      eLpNorm ((seed S P).stokesAt a r f) 8 (dx (exterior K a)) ≤
        ENNReal.ofReal (C * r ^ (-(3/8:ℝ))) * eLpNorm f 2 (dx (exterior K a)) := by
  have F := complete_fixed H.hilbert
  obtain ⟨C,hC,h⟩ := Window.high (ClassicalOff.low (StokesLp.estimates F.toBaseVelocity))
    (StokesLp.projection F.toBaseVelocity) F.duality F.valid.compose false hk
    (le_refl (2:ℝ)) (by norm_num : (2:ℝ) ≤ 8)
  refine ⟨C,hC,?_⟩
  intro r hr f hf
  have h₀ : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have hb := h a ha 0 h₀ 0 r (by rwa [sub_zero]) f hf
  have hd : decay r 2 8 0 = r ^ (-(3/8:ℝ)) := by norm_num [decay, ENNReal.toReal_inv]
  simp only [Window.velocity,flow,Bool.false_eq_true,↓reduceIte,Data.raw,sub_zero,
    ENNReal.ofReal_ofNat,hd] at hb
  exact hb

private theorem sup_bound (H : Initial K S P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (A : StokesEight.Spatial K (seed S P) a) (hk : 0 < k) :
    ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ioc 0 k, ∀ f, Good (exterior K a) 2 f →
      ∀ᵐ y ∂dx (exterior K a), ‖Dx 0 ((seed S P).stokesAt a t f) y‖ₑ ≤
        ENNReal.ofReal (B * t ^ (-(1:ℝ))) * eLpNorm f 2 (dx (exterior K a)) := by
  obtain ⟨C,hC,hb⟩ := eight H hk ha
  obtain ⟨B,hA,hsp⟩ := A
  refine ⟨B * C * (k+2),by positivity,?_⟩
  intro t ht f hf
  have ht' := ht.1
  let s := t / (k+2)
  let r := t - s
  have hs : s ∈ Ioc (0:ℝ) 1 :=
    ⟨by unfold s; positivity,(div_le_one (by positivity)).mpr (by linarith [ht.2])⟩
  have hsr : s ≤ r := by
    change s ≤ t-s
    have hu : s ≤ t/2 := div_le_div_of_nonneg_left ht'.le (by norm_num) (by linarith)
    linarith
  have hr : r ∈ Ioc 0 k := ⟨hs.1.trans_le hsr,(sub_le_self _ hs.1.le).trans ht.2⟩
  let g := (seed S P).stokesAt a r f
  have hf' : MemLp f 2 (dx (exterior K a)) := by
    simpa only [ENNReal.ofReal_ofNat] using hf.1
  have h8 := hb r hr f hf
  have hg : MemLp g 8 (dx (exterior K a)) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (8:ℝ≥0∞) ≠ 0)).mpr
      (h8.trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hf'.eLpNorm_lt_top))
  have L := H.restart a ha 2 one_lt_two le_rfl
  have hsol : Solenoidal (exterior K a) g := by
    simpa only [g, Data.raw, sub_zero] using L.solenoidal r hr.1 f hf
  have he : (seed S P).stokesAt a t f =ᵐ[dx (exterior K a)]
      ((build K S P).evolution K).forward a 0 s 0 g := by
    rw [Initial.forward]
    have h := L.semigroup r s hr.1 hs.1 f hf false 0
    rw [show r+s = t from sub_add_cancel t s] at h
    simpa only [g,component, Bool.false_eq_true,↓reduceIte,Data.raw,sub_zero] using h.symm
  have hs' := hs.1
  obtain ⟨w,hw,hlip⟩ := hsp s hs g hg hsol
  rw [Initial.forward] at he
  simp only [Data.raw,sub_zero] at he
  have hdiff := derivative (VolterraBridge.open_domain H.body a)
    (L := B * s ^ (-(5/8:ℝ)) * (eLpNorm g 8 (dx (exterior K a))).toReal) (by positivity)
    (H.continuous a ha t ht' 2 one_lt_two le_rfl f hf) (he.trans hw.symm) hlip
  filter_upwards [hdiff] with y hy
  rw [← ofReal_norm]
  refine (ENNReal.ofReal_le_ofReal hy).trans ?_
  rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal hg.eLpNorm_ne_top]
  refine (mul_le_mul_right h8 _).trans ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_nonpos hs' hsr (by norm_num : -(3/8:ℝ) ≤ 0)) hC.le) (by positivity)).trans ?_
  rw [mul_mul_mul_comm, ← Real.rpow_add hs',show -(5/8:ℝ) + -(3/8:ℝ) = -1 by norm_num,
    Real.rpow_neg_one,Real.rpow_neg_one]
  unfold s
  rw [inv_div,div_eq_mul_inv]
  exact le_of_eq (by ring)

/-- On each finite window, duality gives the L² to L⁸ velocity
estimate at the first lag. The L⁸ Lipschitz estimate at the remaining
lag yields a derivative sup bound. Interpolate with the given L² bound. -/
theorem four (H : Initial K S P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (A : StokesEight.Spatial K (seed S P) a) (hk : 0 < k) :
    InteriorFour.Stokes24 K ((build K S P).evolution K) a k := by
  obtain ⟨B,hB,hb⟩ := sup_bound H ha A hk
  obtain ⟨D,hD,hd⟩ := stokes_bound (StokesLp.estimates H.toBaseVelocity) one_lt_two le_rfl true
  refine ⟨B + D,add_pos hB hD,?_⟩
  intro t ht f hf
  rw [Initial.forward]
  simp only [Data.raw, sub_zero]
  have hm := (component_mem (StokesLp.estimates H.toBaseVelocity) one_lt_two le_rfl ha
    hf ht.1 true 0).aestronglyMeasurable
  have hl := hd a ha 0 t ht.1 f hf
  have hfin := hf.1.eLpNorm_ne_top
  simp only [Data.raw,sub_zero,component,ite_true,loss,ENNReal.ofReal_ofNat] at hm hl hfin
  have h := interpolate hm (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin) (hb t ht f hf) hl
  apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
  rw [ENNReal.rpow_two, ENNReal.rpow_two, mul_pow]
  refine h.trans ?_
  rw [mul_mul_mul_comm, ← sq]
  exact mul_le_mul_left (powers hB hD ht.1) _

/-- In all five conditional linear results one may supply the spatial
L⁸ estimate in place of the L² to L⁴ derivative bound. This implication
does not use time differentiation of the semigroup. -/
theorem primary (H : Initial K S P) (A : ∀ a ∈ Ioc (0:ℝ) (1/4),
    StokesEight.Spatial K (seed S P) a) :
    Primary K S P :=
  ⟨H,fun a ha _ hk => four H ha (A a ha) hk⟩

end Finn.StokesDerivative
