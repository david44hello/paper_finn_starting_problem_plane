-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StokesPrimary
public import Finn.AnalyticTime

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesEight

open VolterraSpace FixedDomain ClassicalData SpatialEmbedding

/-! Construct the L⁸ family from the same projected operators as the
linear theory. The extra estimates needed in Theorem 1 are stated
directly on the given velocity and projection. -/

attribute [local instance] SpatialEmbedding.fact8

variable {K Ω : Set Plane} {S : FixedDomain.Semigroup} {P : Field → Field}
  {a t s : ℝ} {D : FixedDomain.Data}

open Classical in
def action (K : Set Plane) (D : FixedDomain.Data) (a t : ℝ) (x : L (exterior K a)) :
    L (exterior K a) :=
  let w := vel D a t x
  if h : MemLp w 8 (dx (exterior K a)) then h.toLp w else 0

/-- The sole L⁸ estimate used for the linear statements. -/
def Spatial (K : Set Plane) (D : FixedDomain.Data) (a : ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ f : Field,
    let Ω := exterior K a
    MemLp f 8 (dx Ω) → Solenoidal Ω f →
    ∃ w : Field, w =ᵐ[dx Ω] D.stokesAt a t f ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω,
        dist (w x) (w y) ≤ B * t ^ (-(5/8:ℝ)) * (eLpNorm f 8 (dx Ω)).toReal * dist x y

/-- Temporal derivative of the projected velocity and spatial Lipschitz
regularization for solenoidal data, at one fixed scale. -/
structure Estimates (K : Set Plane) (D : FixedDomain.Data) (a : ℝ) : Prop where
  time : ∃ M : ℝ, 0 < M ∧ ∀ t ∈ Ioc (0:ℝ) 2, ∀ x : L (exterior K a),
    DifferentiableAt ℝ (fun r => action K D a r x) t ∧
    ‖deriv (fun r => action K D a r x) t‖ ≤ M / t * ‖x‖
  spatial : Spatial K D a

theorem clm {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (f : X → Y) (hs : ∀ x y, f (x-y) = f x - f y)
    {B : ℝ} (hB : 0 ≤ B) (hb : ∀ x, ‖f x‖ ≤ B * ‖x‖) :
    ∃ A : X →L[ℝ] Y, ∀ x, A x = f x := by
  have hl : LipschitzWith ⟨B,hB⟩ f := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm_sub,dist_eq_norm_sub,← hs]
    exact hb (x-y)
  exact ⟨(AddMonoidHom.ofMapSub f hs).toRealLinearMap hl.continuous,fun _ => rfl⟩

variable (H : Initial K S P) (ha : a ∈ Ioc (0:ℝ) (1/4))
include H ha

theorem project :
    ∃ C : ℝ, 0 < C ∧ ∀ f : Field, MemLp f 8 (dx (exterior K a)) →
      let g := (seed S P).projection a f
      MemLp g 8 (dx (exterior K a)) ∧ Solenoidal (exterior K a) g ∧
      eLpNorm g 8 (dx (exterior K a)) ≤ ENNReal.ofReal C * eLpNorm f 8 (dx (exterior K a)) := by
  obtain ⟨C,hC,h⟩ := StokesLp.projection H.toBaseVelocity 8 (by norm_num)
  exact ⟨C,hC,by simpa only [ENNReal.ofReal_ofNat] using h a ha⟩

theorem bound (k : ℝ) (hk : 0 < k) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc 0 k, ∀ f : Field, MemLp f 8 (dx (exterior K a)) →
      eLpNorm (vel (seed S P) a t f) 8 (dx (exterior K a)) ≤
        ENNReal.ofReal C * eLpNorm f 8 (dx (exterior K a)) := by
  have F := complete_fixed H.hilbert
  obtain ⟨A,hA,h⟩ := Window.high (ClassicalOff.low (StokesLp.estimates F.toBaseVelocity))
    (StokesLp.projection F.toBaseVelocity) F.duality F.valid.compose false hk
    (by norm_num : (2:ℝ) ≤ 8) le_rfl
  obtain ⟨B,hB,hp⟩ := project H ha
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro t ht f hf
  have h₀ : MeasurableSpeed 0 := ⟨measurable_const, fun _ => ⟨le_rfl,zero_le_one⟩⟩
  obtain ⟨hm,hs,hb⟩ := hp f hf
  have hu := h a ha 0 h₀ 0 t (by rwa [sub_zero]) ((seed S P).projection a f)
    ⟨by simpa only [ENNReal.ofReal_ofNat] using hm,hs⟩
  have he : decay t 8 8 0 = 1 := by norm_num [decay, ENNReal.toReal_inv]
  simp only [Window.velocity,Window.flow,Bool.false_eq_true,↓reduceIte,Data.raw,sub_zero,
    ENNReal.ofReal_ofNat,he,mul_one] at hu
  rw [ENNReal.ofReal_mul hA.le,mul_assoc]
  exact hu.trans (mul_le_mul_right hb _)

theorem sub (ht : 0 < t) {f g : Field} (hf : MemLp f 8 (dx (exterior K a)))
    (hg : MemLp g 8 (dx (exterior K a))) :
    vel (seed S P) a t (f-g) =ᵐ[dx (exterior K a)]
      vel (seed S P) a t f - vel (seed S P) a t g := by
  have h := H.subtract a ha t ht 8 (by norm_num)
  unfold StokesLp.Subtractive at h
  simp only [ENNReal.ofReal_ofNat] at h
  exact h f g hf hg

theorem congr (ht : 0 < t) {f g : Field} (hf : MemLp f 8 (dx (exterior K a)))
    (hg : MemLp g 8 (dx (exterior K a))) (he : f =ᵐ[dx (exterior K a)] g) :
    vel (seed S P) a t f =ᵐ[dx (exterior K a)] vel (seed S P) a t g := by
  obtain ⟨C,_,h⟩ := bound H ha t ht
  have hb := h t ⟨ht,le_rfl⟩ _ (hf.sub hg)
  rw [eLpNorm_congr_ae (sub H ha ht hf hg),
    eLpNorm_congr_ae (he.sub (EventuallyEq.rfl (f := g))),sub_self,eLpNorm_zero,mul_zero] at hb
  have hz := (eLpNorm_eq_zero_iff (by norm_num : (8:ℝ≥0∞) ≠ 0)).mp (nonpos_iff_eq_zero.mp hb)
  filter_upwards [hz] with y hy
  exact sub_eq_zero.mp hy

theorem represents (ht : 0 < t) (x : L (exterior K a)) :
    ⇑(action K (seed S P) a t x) =ᵐ[dx (exterior K a)] vel (seed S P) a t x := by
  obtain ⟨C,_,h⟩ := bound H ha t ht
  have hm := (memLp_iff_eLpNorm_of_ne_zero (by norm_num : (8:ℝ≥0∞) ≠ 0)).mpr
    ((h t ⟨ht,le_rfl⟩ _ (Lp.memLp x)).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (Lp.memLp x).eLpNorm_lt_top))
  simp only [action,dite_eq_left hm]
  exact hm.coeFn_toLp

theorem operator (t : ℝ) (ht : 0 < t) :
    ∃ A : L (exterior K a) →L[ℝ] L (exterior K a),
      ∀ x, A x = action K (seed S P) a t x := by
  obtain ⟨C,hC,h⟩ := bound H ha t ht
  refine clm _ ?_ hC.le ?_
  · intro x y
    apply Lp.ext
    exact (represents H ha ht (x-y)).trans ((congr H ha ht (Lp.memLp _) ((Lp.memLp x).sub
      (Lp.memLp y)) (Lp.coeFn_sub x y)).trans ((sub H ha ht (Lp.memLp x) (Lp.memLp y)).trans
        (((represents H ha ht x).symm.sub (represents H ha ht y).symm).trans (Lp.coeFn_sub _ _).symm)))
  intro x
  rw [Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (represents H ha ht x)]
  have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.memLp x).eLpNorm_ne_top) (h t ⟨ht,le_rfl⟩ _ (Lp.memLp x))
  rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal hC.le] at hb

theorem on_good (ht : 0 < t) {f : Field} (hf : MemLp f 8 (dx (exterior K a)))
    (hs : Solenoidal (exterior K a) f) :
    (seed S P).stokesAt a t f =ᵐ[dx (exterior K a)]
      action K (seed S P) a t (hf.toLp f) := by
  have hv := H.velocity a ha t ht 8 (by norm_num) f
  simp only [ENNReal.ofReal_ofNat] at hv
  exact (hv hf hs).2.trans ((congr H ha ht hf (Lp.memLp _) hf.coeFn_toLp.symm).trans
    (represents H ha ht _).symm)

theorem composition (hs : 0 < s) (ht : 0 < t) (x : L (exterior K a)) :
    action K (seed S P) a s (action K (seed S P) a t x) =
      action K (seed S P) a (t+s) x := by
  obtain ⟨_,_,hproj⟩ := project H ha
  obtain ⟨hm,hsol,_⟩ := hproj _ (Lp.memLp x)
  have F := complete_fixed H.hilbert
  have h₀ : MeasurableSpeed 0 := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have h := F.valid.compose.1 false 8 (by norm_num) a ha 0 h₀ 0 t ht
    ((seed S P).projection a x) ⟨by simpa only [ENNReal.ofReal_ofNat] using hm,hsol⟩
  obtain ⟨_,hn,hc⟩ := h
  have he := hc (t+s) (lt_add_of_pos_right _ hs)
  simp only [Window.velocity,Window.flow,Bool.false_eq_true,↓reduceIte,Data.raw,sub_zero,
    add_sub_cancel_left] at hn he
  have heq := represents H ha ht x
  have hw := (Lp.memLp _).ae_eq heq
  have hv := H.velocity a ha s hs 8 (by norm_num) (vel (seed S P) a t x)
  simp only [ENNReal.ofReal_ofNat] at hv
  apply Lp.ext
  refine (represents H ha hs _).trans ((congr H ha hs (Lp.memLp _) hw heq).trans ?_)
  exact (hv hw hn).2.symm.trans (he.symm.trans (represents H ha (add_pos ht hs) x).symm)

theorem supremum :
    ∃ C : ℝ, 0 < C ∧ ∀ t > 0, ∀ x : L (exterior K a),
      eLpNorm (⇑(action K (seed S P) a t x)) ⊤ (dx (exterior K a)) ≤
        ENNReal.ofReal (C * t ^ (-(1/8:ℝ)) * ‖x‖) := by
  obtain ⟨A,hA,h⟩ := (StokesLp.estimates H.toBaseVelocity).2 8 (by norm_num)
  obtain ⟨B,hB,hp⟩ := project H ha
  refine ⟨A*B,mul_pos hA hB,?_⟩
  intro t ht x
  obtain ⟨hm,hs,hb⟩ := hp _ (Lp.memLp x)
  have hu := h a ha 0 t ht ((seed S P).projection a x)
    (by simpa only [ENNReal.ofReal_ofNat] using hm) hs
  have he : decay t 8 ⊤ 0 = t ^ (-(1/8:ℝ)) := by simp [decay]
  simp only [Data.raw,sub_zero,ENNReal.ofReal_ofNat,he] at hu
  rw [eLpNorm_congr_ae (represents H ha ht x),Lp.norm_def,
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_toReal (Lp.memLp x).eLpNorm_ne_top,
    mul_right_comm A B,ENNReal.ofReal_mul (show 0 ≤ A * t ^ (-(1/8:ℝ)) by positivity),mul_assoc]
  exact hu.trans (mul_le_mul_right hb _)

end Finn.StokesEight
