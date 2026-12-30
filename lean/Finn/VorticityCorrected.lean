-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityAverage

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Lemma 5, first step of the representation. Subtracting the mass
times ρ produces two mean-zero sources. No divergence solver is needed
for this step. -/

def centered (a ρ : Scalar) : Scalar := fun y => a y - (∫ z, a z) * ρ y

def q' (ζ ρ : Scalar) (v : Flow) (ψ : ℝ → Scalar) (t : ℝ) := centered (cutError ζ v ψ t) ρ

def b₀' (ζ ρ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (t : ℝ) :=
  centered (b₀ ζ h v F t) ρ

def driftSource (ρ : Scalar) (h m : ℝ) (i : Fin 2) (y : Plane) :=
  if i = 0 then h * m * ρ y else 0

def diffusionSource (ρ : Scalar) (m : ℝ) (i j : Fin 2) (y : Plane) :=
  if i = j then -(m * ρ y) else 0

/-- The tested distribution W = curl ṽ - (q - mρ). -/
def wTerm (ζ ρ : Scalar) (v : Flow) (ψ : ℝ → Scalar) (g : Scalar) (t : ℝ) (y : Plane) :=
  curlTerm (cutVelocity ζ v ψ t y) g y - q' ζ ρ v ψ t y * g y

def wBalance (ζ ρ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (ψ : ℝ → Scalar)
    (f : Probe) (p : ST) : ℝ :=
  let t := p.1
  let y := p.2
  let g := slice f t
  wTerm ζ ρ v ψ (adj h f t) t y + forceTerm (cutForce ζ F t y) g y + b₀' ζ ρ h v F t y * g y -
    (∑ i, (b₁ ζ h v F i t y + driftSource ρ (h t) (m ζ v ψ t) i y) * Dx i g y) +
    ∑ i, ∑ j, (b₂ ζ v i j t y + diffusionSource ρ (m ζ v ψ t) i j y) * Dx i (Dx j g) y

variable {ζ ρ : Scalar} {h : ℝ → ℝ} {I : Set ℝ} {Ω : Set Plane}
  {v : Flow} {F : Stress} {ψ : ℝ → Scalar} {f : Probe}

theorem centered_zero (hr : UnitBump ρ) {a : Scalar} (ha : Integrable a) :
    ZeroIntegral (centered a ρ) := by
  have hb := (hr.1.1.continuous.integrable_of_hasCompactSupport
    (μ := volume) hr.1.2.1).const_mul (∫ z, a z)
  refine ⟨ha.sub hb, (integral_sub ha hb).trans ?_⟩
  simp [integral_const_mul, hr.2]

theorem centered_support {a : Scalar} (ha : tsupport a ⊆ band) :
    tsupport (centered a ρ) ⊆ band ∪ tsupport ρ := by
  refine closure_minimal ?_ (compact_band.isClosed.union (isClosed_tsupport _))
  intro y hy
  by_contra he
  have ha' : y ∉ tsupport a := fun h₁ => he (Or.inl (ha h₁))
  have hb : y ∉ tsupport ρ := fun h₁ => he (Or.inr h₁)
  exact hy (by simp [centered, image_eq_zero_of_notMem_tsupport ha',
    image_eq_zero_of_notMem_tsupport hb])

theorem q'_zero (hz : Mask ζ) (hr : UnitBump ρ) {t : ℝ} (hs : Stream (v t) (ψ t)) :
    ZeroIntegral (q' ζ ρ v ψ t) := centered_zero hr (q_integrable hz hs)

theorem b₀'_zero (hr : UnitBump ρ) {t : ℝ} (hb : Integrable (b₀ ζ h v F t)) :
    ZeroIntegral (b₀' ζ ρ h v F t) := centered_zero hr hb

def massTerms (ζ ρ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (ψ : ℝ → Scalar)
    (f : Probe) (p : ST) :=
  gHat ζ h v F p.1 * (ρ p.2 * f p) - m ζ v ψ p.1 * (ρ p.2 * dt f p)

theorem wBalance_eq :
    wBalance ζ ρ h v F ψ f = streamBalance ζ h v F ψ f - massTerms ζ ρ h v F ψ f := by
  funext p
  simp only [wBalance, streamBalance, massTerms, wTerm, errors, b₀', q', centered,
    gHat, m, cutError, adj, Δs, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Fin.sum_univ_two, driftSource, diffusionSource]
  simp only [↓reduceIte, one_ne_zero, zero_ne_one, slice]
  ring

theorem mass_equation (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hz : Mask ζ)
    (hr : UnitBump ρ) (hs : Streams I v ψ) (hf : ScalarTest I f) :
    IteratedZero (massTerms ζ ρ h v F ψ f) := by
  have hi (g : Probe) (hg : ContDiff ℝ ∞ g) (c t : ℝ) :
      Integrable (fun y => c * (ρ y * g (t,y))) :=
    ((hr.1.1.continuous.mul (smooth_slice hg t).continuous).integrable_of_hasCompactSupport
      hr.1.2.1.mul_right).const_mul c
  refine ⟨ae_of_all _ (fun t => (hi f hf.1 (gHat ζ h v F t) t).sub
    (hi (dt f) hf.dt.1 (m ζ v ψ t) t)), ?_⟩
  have he : (fun t => ∫ y, massTerms ζ ρ h v F ψ f (t,y)) =
      fun t => average ρ f t * gHat ζ h v F t - deriv (average ρ f) t * m ζ v ψ t := by
    funext t
    rw [average_deriv hr hf]
    simp only [massTerms, integral_sub (hi f hf.1 _ t) (hi (dt f) hf.dt.1 _ t),
      integral_const_mul, average]
    ring
  rw [he]
  exact mean_identity hm ho hz hs (average_test hr hf)

theorem IteratedZero.sub {a b : Probe} (ha : IteratedZero a) (hb : IteratedZero b) :
    IteratedZero (a - b) := by
  have he : (fun t => ∫ y, (a - b) (t,y)) =ᵐ[volume]
      fun t => (∫ y, a (t,y)) - ∫ y, b (t,y) := by
    filter_upwards [ha.1, hb.1] with t ht hu using integral_sub ht hu
  refine ⟨?_, (ha.2.1.sub hb.2.1).congr he.symm, (integral_congr_ae he).trans ?_⟩
  · filter_upwards [ha.1, hb.1] with t ht hu using ht.sub hu
  · rw [integral_sub ha.2.1 hb.2.1, ha.2.2, hb.2.2, sub_zero]

/-- The equation for W, before representing b₀ - ĝρ as a divergence. -/
theorem w_equation (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω) (hz : Mask ζ)
    (hr : UnitBump ρ) (hs : Streams I v ψ) (hf : ScalarTest I f) :
    IteratedZero (wBalance ζ ρ h v F ψ f) := by
  rw [wBalance_eq]
  exact (stream_equation hm ho hz hs hf).sub (mass_equation hm ho hz hr hs hf)

end Finn.Vorticity
