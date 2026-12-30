-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityCorrected

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Interface for the annular divergence solver. Its only required identity
is the ordinary weak spatial divergence equation. The transport and
diffusion terms from mρ are incorporated explicitly below. -/

def DivPrimitive (a : Scalar) (B : Field) : Prop :=
  ∀ g, SmoothTest univ g → ZeroIntegral (fun y => a y * g y + ∑ i, B y i * Dx i g y)

def b₁' (ζ ρ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (ψ : ℝ → Scalar)
    (B : Flow) (i : Fin 2) (t : ℝ) (y : Plane) :=
  b₁ ζ h v F i t y + driftSource ρ (h t) (m ζ v ψ t) i y + B t y i

def b₂' (ζ ρ : Scalar) (v : Flow) (ψ : ℝ → Scalar) (i j : Fin 2) (t : ℝ) (y : Plane) :=
  b₂ ζ v i j t y + diffusionSource ρ (m ζ v ψ t) i j y

def positiveBalance (ζ ρ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (ψ : ℝ → Scalar)
    (B : Flow) (f : Probe) (p : ST) : ℝ :=
  let t := p.1
  let y := p.2
  let g := slice f t
  wTerm ζ ρ v ψ (adj h f t) t y + forceTerm (cutForce ζ F t y) g y -
    (∑ i, b₁' ζ ρ h v F ψ B i t y * Dx i g y) +
    ∑ i, ∑ j, b₂' ζ ρ v ψ i j t y * Dx i (Dx j g) y

variable {ζ ρ : Scalar} {h : ℝ → ℝ} {I : Set ℝ} {Ω : Set Plane}
  {v B : Flow} {F : Stress} {ψ : ℝ → Scalar} {f : Probe} {t : ℝ}

theorem ScalarTest.spatial (hf : ScalarTest I f) (t : ℝ) : SmoothTest univ (slice f t) := by
  have hk := hf.2.1.image continuous_snd
  refine ⟨smooth_slice hf.1 t, hk.of_isClosed_subset (isClosed_tsupport _) ?_, subset_univ _⟩
  exact closure_minimal (fun y hy => ⟨(t,y), subset_tsupport f hy, rfl⟩) hk.isClosed

theorem support_b₁' (hz : Mask ζ) (hr : UnitBump ρ) (hB : tsupport (B t) ⊆ annulus)
    (i : Fin 2) :
    tsupport (b₁' ζ ρ h v F ψ B i t) ⊆ annulus := by
  have he : tsupport (b₁' ζ ρ h v F ψ B i t) ⊆ (band ∪ tsupport ρ) ∪ tsupport (B t) := by
    refine closure_minimal ?_
      ((compact_band.isClosed.union (isClosed_tsupport _)).union (isClosed_tsupport _))
    intro y hy
    by_contra hh
    have ha : y ∉ tsupport (b₁ ζ h v F i t) := fun ha =>
      hh (Or.inl (Or.inl (hz.support_b₁ h v F i t ha)))
    have hb : y ∉ tsupport ρ := fun hb => hh (Or.inl (Or.inr hb))
    have hc : y ∉ tsupport (B t) := fun hc => hh (Or.inr hc)
    exact hy (by simp [b₁', driftSource, image_eq_zero_of_notMem_tsupport ha,
      image_eq_zero_of_notMem_tsupport hb, image_eq_zero_of_notMem_tsupport hc])
  exact he.trans (union_subset (union_subset band_subset hr.1.2.2) hB)

theorem support_b₂' (hz : Mask ζ) (i j : Fin 2) :
    tsupport (b₂' ζ ρ v ψ i j t) ⊆ band ∪ tsupport ρ := by
  refine closure_minimal ?_ (compact_band.isClosed.union (isClosed_tsupport _))
  intro y hy
  by_contra hh
  have ha : y ∉ tsupport (b₂ ζ v i j t) := fun ha => hh (Or.inl (hz.support_b₂ v i j t ha))
  have hb : y ∉ tsupport ρ := fun hb => hh (Or.inr hb)
  exact hy (by simp [b₂', diffusionSource, image_eq_zero_of_notMem_tsupport ha,
    image_eq_zero_of_notMem_tsupport hb])

theorem IteratedZero.replace {a b : Probe} (ha : IteratedZero a)
    (he : ∀ᵐ t : ℝ, ZeroIntegral (fun y => a (t,y) - b (t,y))) : IteratedZero b := by
  have hb : ∀ᵐ t : ℝ, Integrable (slice b t) := by
    filter_upwards [ha.1, he] with t ht hd
    have hh := ht.sub' hd.1
    simp only [slice, sub_sub_cancel] at hh
    exact hh
  have hh : (fun t => ∫ y, a (t,y)) =ᵐ[volume] fun t => ∫ y, b (t,y) := by
    filter_upwards [ha.1, hb, he] with t ht hu hd
    exact sub_eq_zero.mp ((integral_sub ht hu).symm.trans hd.2)
  exact ⟨hb, ha.2.1.congr hh, (integral_congr_ae hh).symm.trans ha.2.2⟩

/-- Purely positive-order annular sources, conditional only on the indicated
divergence primitive in addition to the inputs of w_equation. -/
theorem positive_equation (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω)
    (hz : Mask ζ) (hr : UnitBump ρ) (hs : Streams I v ψ)
    (hB : ∀ᵐ t : ℝ, t ∈ I → DivPrimitive (b₀' ζ ρ h v F t) (B t))
    (hf : ScalarTest I f) : IteratedZero (positiveBalance ζ ρ h v F ψ B f) := by
  apply (w_equation hm ho hz hr hs hf).replace
  filter_upwards [hB] with t ht
  by_cases he : t ∈ I
  · convert ht he _ (hf.spatial t) using 1
    funext y
    simp only [wBalance, positiveBalance, b₁', b₂', Fin.sum_univ_two]
    ring
  · simp [wBalance, positiveBalance, (hf.off he).1, Dx_zero_fn, ZeroIntegral]

/-- Local integrability of the stress components suffices for the order-zero
source to have an ordinary finite integral at a specified time. -/
theorem b₀_integrable (hz : Mask ζ) (hs : Stream (v t) (ψ t))
    (hF : ∀ i j, LocallyIntegrable (fun y => A (F t y) i j) volume) :
    Integrable (b₀ ζ h v F t) := by
  have hk (i : Fin 2) := (hz.Dx_test i).2.1
  have hc : HasCompactSupport (comm ζ (h t)) :=
    ((hk 0).smul_left (f := fun _ => h t)).add
      (((hk 0).fderiv_apply ℝ (axis 0)).add ((hk 1).fderiv_apply ℝ (axis 1)))
  have ht : SmoothTest univ (comm ζ (h t)) :=
    ⟨smooth_comm hz.smooth _, hc, subset_univ _⟩
  exact (integrable_curlTerm hs ht).add (integrable_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => (hF i j).integrable_smul_right_of_hasCompactSupport
      (smooth_Dx (smooth_Dx hz.smooth i) j).continuous ((hk i).fderiv_apply ℝ (axis j)))))

end Finn.Vorticity
