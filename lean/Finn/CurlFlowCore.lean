-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.BiotCurl
public import Finn.FarSource

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.CurlFlow
open Vorticity FarSource Finn.Representation

/-! Whole-plane curl evolution in Lemmas 5 and 9. The same coefficients
are used before and after subtracting the inverse curl. Only the first
and second derivatives and the stress enter the resulting equation. -/

def corrected (ζ ρ : Scalar) (v : Flow) (ψ : ℝ → Scalar) : Flow :=
  fun s => cutVelocity ζ v ψ s - biot (q' ζ ρ v ψ s)

def balance (h : Speed) (w : Flow) (c : Coefficients) (f : Probe) (x : ST) : ℝ :=
  let s := x.1
  let y := x.2
  let g := slice f s
  curlTerm (w s y) (adj h f s) y + forceTerm (c.force s y) g y -
    (∑ i, c.first i s y * Dx i g y) +
    ∑ i, ∑ j, c.second i j s y * Dx i (Dx j g) y

def equation (I : Set ℝ) (h : Speed) (w : Flow) (c : Coefficients) : Prop :=
  ∀ f, ScalarTest I f → IteratedZero (balance h w c f)

variable {I : Set ℝ} {ζ ρ : Scalar} {h : Speed} {v B : Flow} {F : Stress}
  {ψ : ℝ → Scalar} {p r C l : ℝ≥0∞} {s : ℝ} {g a : Scalar}

theorem adj_test (h : Speed) {f : Probe} (hf : ScalarTest I f) (s : ℝ) :
    SmoothTest univ (adj h f s) := by
  have hk := (hf.spatial s).2.1
  refine ⟨smooth_adj hf.1 s, ?_, subset_univ _⟩
  have hd (i : Fin 2) : HasCompactSupport (Dx i (slice f s)) := hk.fderiv_apply ℝ (axis i)
  exact ((hf.dt.spatial s).2.1.add ((hd 0).smul_left (f := fun _ => h s))).add
    (((hd 0).fderiv_apply ℝ (axis 0)).add ((hd 1).fderiv_apply ℝ (axis 1)))

/-- The only change in a spatial pairing has an absolutely convergent
integral equal to zero. -/
theorem curl_difference (u : Field) (hs : tsupport a ⊆ annulus)
    (ha : Integrable a) (hg : SmoothTest univ g) :
    ZeroIntegral (fun y => (curlTerm (u y) g y - a y * g y) -
      curlTerm ((u - biot a) y) g y) := by
  obtain ⟨hi, hj, he⟩ := Biot.curl hs ha hg
  have hz : ZeroIntegral (fun y => curlTerm (biot a y) g y - a y * g y) :=
    ⟨hi.sub hj, (integral_sub hi hj).trans (sub_eq_zero.mpr he)⟩
  convert hz using 1
  funext y
  simp only [Pi.sub_apply, curlTerm_eq, inner_sub_left]
  ring

/-- This conversion only uses integrability and support of the error on
the time interval. It preserves both integrability clauses of IteratedZero. -/
theorem of_tested {u : Flow} {c : Coefficients}
    (ht : ∀ f, ScalarTest I f → IteratedZero (c.balance h u f))
    (ha : ∀ᵐ s : ℝ, s ∈ I → tsupport (c.error s) ⊆ annulus ∧ Integrable (c.error s)) :
    equation I h (fun s => u s - biot (c.error s)) c := by
  intro f hf
  apply (ht f hf).replace
  filter_upwards [ha] with s hs
  by_cases hi : s ∈ I
  · simpa only [Coefficients.balance, balance, add_sub_add_right_eq_sub, sub_sub_sub_cancel_right]
      using curl_difference (u s) (hs hi).1 (hs hi).2 (adj_test h hf s)
  · simp [Coefficients.balance, balance, hf.adj_off hi, curlTerm, Dx_zero_fn, ZeroIntegral]

theorem equation_of_equations (he : Equations I ζ ρ h v F ψ B)
    (ha : ∀ᵐ s : ℝ, s ∈ I → Integrable (q' ζ ρ v ψ s)) :
    equation I h (corrected ζ ρ v ψ) (coefficients ζ ρ h v F ψ B) := by
  apply of_tested he.tested
  filter_upwards [ha] with s hs
  exact fun hi => ⟨(centered_support (he.mask.support_q (v s) (ψ s))).trans
    (union_subset band_subset he.bump.1.2.2), hs hi⟩

theorem equation_of_system (hs : FarSource.System I ζ ρ h v F ψ B p r C) :
    equation I h (corrected ζ ρ v ψ) (coefficients ζ ρ h v F ψ B) :=
  equation_of_equations hs.toEquations (ae_of_all _ fun s hi => (hs.velocity s hi).meanZero.1)

/-- The gradient pairing is integrable and vanishes for each test. -/
theorem divergence {u : Field} (hu : MemLp u l volume) (hl : 1 ≤ l)
    (hd : Solenoidal univ u) (hs : tsupport a ⊆ annulus) (ha : Integrable a)
    (hg : SmoothTest univ g) :
    ZeroIntegral (fun y => ∑ i, (u - biot a) y i * Dx i g y) := by
  have hi : Integrable (fun y => ∑ i, u y i * Dx i g y) := by
    refine integrable_finsetSum _ fun i _ => ?_
    exact ((hu.eval_piLp i).locallyIntegrable hl).integrable_smul_right_of_hasCompactSupport
      (smooth_Dx hg.1 i).continuous (hg.2.1.fderiv_apply ℝ (axis i))
  have he := hd g hg
  rw [dx, Measure.restrict_univ] at he
  simp only [Pi.sub_apply, PiLp.sub_apply, sub_mul, Finset.sum_sub_distrib]
  exact ZeroIntegral.sub ⟨hi, he⟩ (Biot.divergence hs ha hg)

theorem solenoidal_of_system (hs : FarSource.System I ζ ρ h v F ψ B p r C) (hi : s ∈ I)
    (hu : MemLp (cutVelocity ζ v ψ s) l volume) (hl : 1 ≤ l) :
    Solenoidal univ (corrected ζ ρ v ψ s) := by
  intro g hg
  rw [dx, Measure.restrict_univ]
  have hq := hs.velocity s hi
  exact (divergence hu hl (hs.solenoidal s hi) hq.error.support hq.meanZero.1 hg).2

end Finn.CurlFlow
