-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.AnnulusInputs
public import Finn.MildWeakPropagation
public import Finn.DirichletParts

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.AnnulusBuild

/-! Construct the velocity in the Banach space on the fluid. Test it
there by continuous linear maps and only then extend by zero. -/

abbrev Four (Ω : Set Plane) := Lp Vec 4 (dx Ω)

variable {Ω : Set Plane} {f g : Field} {φ : Plane → ℝ}

open Classical in
def pack (Ω : Set Plane) (f : Field) : Four Ω :=
  if hf : MemLp f 4 (dx Ω) then hf.toLp f else 0

theorem pack_eq (hf : MemLp f 4 (dx Ω)) : pack Ω f = hf.toLp f :=
  dite_eq_left hf

theorem pack_sub (hf : MemLp f 4 (dx Ω)) (hg : MemLp g 4 (dx Ω)) :
    pack Ω (f-g) = pack Ω f - pack Ω g := by
  rw [pack_eq (hf.sub hg), pack_eq hf, pack_eq hg, MemLp.toLp_sub]

theorem pack_scale (hf : MemLp f 4 (dx Ω)) (c : ℝ) :
    pack Ω (c • f) = c • pack Ω f := by
  rw [pack_eq (hf.const_smul c), pack_eq hf, MemLp.toLp_const_smul]

theorem pack_congr (hf : MemLp f 4 (dx Ω)) (he : g =ᵐ[dx Ω] f) :
    pack Ω g = pack Ω f := by
  have hg := hf.ae_eq he.symm
  rw [pack_eq hf, pack_eq hg]
  exact Lp.ext (hg.coeFn_toLp.trans (he.trans hf.coeFn_toLp.symm))

theorem test_mem (hg : SmoothTest Ω g) : MemLp g (4/3) (dx Ω) :=
  (hg.1.continuous.memLp_of_hasCompactSupport hg.2.1).restrict _

scoped instance four_one : Fact (1 ≤ (4 : ℝ≥0∞)) := ⟨by norm_num⟩
local instance dual_one : Fact (1 ≤ (4/3 : ℝ≥0∞)) := by
  constructor
  rw [← ENNReal.toReal_le_toReal (by norm_num) (by finiteness)]
  norm_num

open Classical in
def observe (Ω : Set Plane) (g : Field) : Four Ω →L[ℝ] ℝ := by
  letI := Tested.conjugate
  exact if hg : MemLp g (4/3) (dx Ω) then
    ((innerSL ℝ (E := Vec)).lpPairing (dx Ω) 4 (4/3)).flip (hg.toLp g)
    else 0

theorem observe_eq (hg : SmoothTest Ω g) (v : Four Ω) :
    observe Ω g v = pairing Ω v g := by
  rw [observe, dite_eq_left (test_mem hg), ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.lpPairing_eq_integral]
  apply integral_congr_ae
  filter_upwards [(test_mem hg).coeFn_toLp] with x hx
  rw [hx]
  rfl

theorem observe_pack (hg : SmoothTest Ω g) (hf : MemLp f 4 (dx Ω)) :
    observe Ω g (pack Ω f) = pairing Ω f g := by
  rw [observe_eq hg, pack_eq hf]
  apply integral_congr_ae
  filter_upwards [hf.coeFn_toLp] with x hx
  rw [hx]

def extend (v : Four Ω) : Field := Ω.indicator (⇑v)

theorem extend_mem (hm : MeasurableSet Ω) (v : Four Ω) : MemLp (extend v) 4 volume :=
  (memLp_indicator_iff_restrict hm.nullMeasurableSet).mpr (Lp.memLp v)

theorem extend_pair (hm : MeasurableSet Ω) (hg : SmoothTest Ω g) (v : Four Ω) :
    pairing univ (extend v) g = observe Ω g v := by
  rw [observe_eq hg, ← Tested.pairing_indicator hm (⇑v) g,
    Tested.pairing_eq_dot hm hg.2.2]
  simp [pairing, dx, Weak.dot, extend]

theorem extend_add (hm : MeasurableSet Ω) (hg : SmoothTest Ω g)
    (v : Four Ω) (hf : MemLp f 4 (dx Ω)) :
    pairing Ω (extend v + f) g = observe Ω g (v + pack Ω f) := by
  have := Tested.conjugate
  rw [map_add, observe_pack hg hf, observe_eq hg,
    Tested.pairing_add (Tested.integrable_inner ((extend_mem hm v).restrict _) (test_mem hg))
      (Tested.integrable_inner hf (test_mem hg)), extend, Tested.pairing_indicator hm]

theorem test_lap (hg : SmoothTest Ω g) : SmoothTest Ω (lap g) := by
  have h i := Tested.smooth_Dx (Tested.smooth_Dx hg i) i
  rw [MildWeak.lap_sum]
  exact ⟨(h 0).1.add (h 1).1,(h 0).2.1.add (h 1).2.1,
    (tsupport_add _ _).trans (union_subset (h 0).2.2 (h 1).2.2)⟩

theorem test_grad (hφ : SmoothTest Ω φ) : SmoothTest Ω (Dirichlet.pressureGrad φ) := by
  have h (i : Fin 2) : tsupport (Dx i φ) ⊆ tsupport φ :=
    tsupport_fderiv_apply_subset ℝ (axis i)
  have hs : tsupport (Dirichlet.pressureGrad φ) ⊆ tsupport φ := by
    refine closure_minimal (fun x hx => ?_) (isClosed_tsupport _)
    by_contra he
    have hz (i : Fin 2) := image_eq_zero_of_notMem_tsupport
      (f := Dx i φ) (x := x) (fun hx => he (h i hx))
    apply hx
    ext i
    fin_cases i <;> simp [Dirichlet.pressureGrad, hz]
  refine ⟨contDiff_euclidean.mpr ?_, hφ.2.1.of_isClosed_subset (isClosed_tsupport _) hs,
    hs.trans hφ.2.2⟩
  intro i
  have hi := Vorticity.smooth_Dx hφ.1 i
  fin_cases i <;> simpa [Dirichlet.pressureGrad] using hi

theorem pair_grad (Ω : Set Plane) (f : Field) (φ : Plane → ℝ) :
    pairing Ω f (Dirichlet.pressureGrad φ) = ∫ y, ∑ i, f y i * Dx i φ y ∂dx Ω := by
  simp [pairing, Dirichlet.pressureGrad, PiLp.inner_apply, RCLike.inner_apply,
    Fin.sum_univ_two, mul_comm]

def Sol (v : Four Ω) : Prop :=
  ∀ φ : Plane → ℝ, SmoothTest Ω φ → observe Ω (Dirichlet.pressureGrad φ) v = 0

theorem sol_pack (hf : MemLp f 4 (dx Ω)) (hs : Solenoidal Ω f) : Sol (pack Ω f) := by
  intro φ hφ
  rw [observe_pack (test_grad hφ) hf, pair_grad]
  exact hs φ ⟨hφ.1,hφ.2.1,subset_univ _⟩

theorem sol_lift (hm : MeasurableSet Ω) (hf : Lift f) : Sol (pack Ω f) := by
  intro φ hφ
  have h := (Geometry.datum_of_smoothTest
    (show SmoothTest univ f from ⟨hf.1,hf.2.1,subset_univ _⟩) hf.2.2.2.1).2
  rw [observe_pack (test_grad hφ) ((Tested.lift_memLp hf).restrict _),
    Tested.pairing_eq_dot hm (test_grad hφ).2.2,
    ← Tested.pairing_eq_dot MeasurableSet.univ (subset_univ _), pair_grad]
  exact h φ ⟨hφ.1,hφ.2.1,subset_univ _⟩

theorem Sol.extend_div {v : Four Ω} (hv : Sol v) (hm : MeasurableSet Ω) :
    Annulus.DivFreeOn Ω (extend v) := by
  intro φ hφ
  have he := extend_pair hm (test_grad hφ) v
  rw [pair_grad, dx, Measure.restrict_univ, hv φ hφ] at he
  exact he

end Finn.AnnulusBuild
