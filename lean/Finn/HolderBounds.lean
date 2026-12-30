-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderWindow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! The tested identity in LateMild starts at 3. To reach the closed
endpoint 3 of LateHolder we use the Stokes variation of constants also
on the first few unit windows, where the energy bound is still uniform. -/

variable {K Ω : Set Plane} {a s t : ℝ} {T : Evolution} {P : Window.Projection}
  {E : Field} {h : Speed} {v : Flow} {M D q : ℝ≥0∞}

/-- The zero-drift formula for this velocity only. All time integrals
here are scalar integrals, required to be integrable. -/
def StokesMild (Ω : Set Plane) (T : Evolution) (a : ℝ) (E : Field) (v : Flow) : Prop :=
  ∀ s ≥ (1:ℝ), ∀ t, t-s ∈ Ioc 0 1 →
    Tested Ω T a 0 E v (fun r => G E (v r)) s t

def Uniform (Ω : Set Plane) (v : Flow) (b : ℝ) (q D : ℝ≥0∞) : Prop :=
  D < ⊤ ∧ ∀ t ≥ b, eLpNorm (v t) q (dx Ω) ≤ D

private theorem open_exterior (hK : Body K) (a : ℝ) : IsOpen (exterior K a) :=
  (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl

/-- The endpoint estimate from LateMild alone. This uses no Stokes
fractional powers and no L² growth estimate. -/
theorem uniform_four (hK : Body K) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : Start h) (hv : WeakSolution (exterior K a) E h 0 v)
    (hx : flowSize (exterior K a) v < ⊤)
    (hm : LateMild K T E) (c : Endpoint (exterior K a) T a E) :
    Uniform (exterior K a) v 4 ⊤ (c.bound (flowSize (exterior K a) v)
      (4 * (flowSize (exterior K a) v * flowSize (exterior K a) v))) := by
  obtain ⟨w,hw,hD⟩ := hm a ha h hh v hv hx
  have hs (r : ℝ) (hr : 3 ≤ r) : Slice (exterior K a) E (w r) (flowSize (exterior K a) v) :=
    slice (Far.far_subset_exterior hK ha) hh hv (by linarith) (hw r hr)
  have hb : MeasurableSpeed unitDrive := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  refine ⟨c.finite hE hx (by finiteness),?_⟩
  intro t ht
  have h₀ : 3 ≤ t-1 := by linarith
  have h₁ : 3 ≤ t := by linarith
  rw [eLpNorm_congr_ae (hw t h₁)]
  exact c.oneUnit (open_exterior hK _) hE hb (by ring) hx (by finiteness)
    (hs _ h₀) (hs _ h₁).two
    (F := negativeProduct w w) (fun r hr => (hs _ (h₀.trans hr.1.le)).stress hx)
    ((duhamel_iff _).mp hD _ h₀ _ h₁ (by linarith))

/-- Uniform L² of the lifted field on [1,4] follows from membership
in the energy class at time 4. -/
private theorem finite_two (hh : Start h) (hv : WeakSolution Ω E h 0 v) :
    ∃ D : ℝ≥0∞, D < ⊤ ∧ ∀ r ∈ Icc (1:ℝ) 4, eLpNorm (v r + E) 2 (dx Ω) ≤ D := by
  refine ⟨_, (hv.2.2.2.1 4 (by norm_num)).2.1, ?_⟩
  intro r hr
  have hr' : r ∈ Icc (0:ℝ) 4 := ⟨zero_le_one.trans hr.1,hr.2⟩
  simpa only [hh.2.2.2 r hr.1,one_smul] using
    le_biSup (fun u => eLpNorm (v u + h u • E) 2 (dx Ω)) hr'

theorem Slice.plus (p : Slice Ω E (v s) M) :
    eLpNorm (v s + E) 4 (dx Ω) ≤ 4 * M + eLpNorm E 4 (dx Ω) :=
  (eLpNorm_add_le (by norm_num)).trans (add_le_add p.four le_rfl)

theorem uniform_two (hK : Body K) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hw : Window K T) (hp : Window.Helmholtz K P) (hid : Smoothing.Projected K T P)
    (hm : LateMild K T E) (hh : Start h) (hv : WeakSolution (exterior K a) E h 0 v)
    (hx : flowSize (exterior K a) v < ⊤) (hS : StokesMild (exterior K a) T a E v) :
    ∃ D, Uniform (exterior K a) v 2 ⊤ D := by
  let Ω := exterior K a
  let M := flowSize Ω v
  obtain ⟨c⟩ := endpoint hw hp hid ha hE
  obtain ⟨hL,hLate⟩ := uniform_four hK hE ha hh hv hx hm c
  obtain ⟨D,hD,hd⟩ := finite_two hh hv
  let Z := 4 * M + eLpNorm E 4 (dx Ω)
  let U := 4 * (M*M) + (D^2 + Z^4) ^ (1/3:ℝ)
  have hM : M < ⊤ := hx
  have hZ : Z < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by finiteness) hM,
    (lift_mem Ω hE 4).eLpNorm_lt_top⟩
  have hU : U < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by finiteness)
    (ENNReal.mul_lt_top hM hM), ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.pow_lt_top hD, ENNReal.pow_lt_top hZ⟩).ne⟩
  refine ⟨_, ENNReal.add_lt_top.mpr ⟨hL,c.finite hE hx hU⟩,?_⟩
  intro t ht
  rcases le_or_gt 4 t with ht₄|ht₄
  · exact (hLate t ht₄).trans le_self_add
  have hs (r : ℝ) (hr : 1 ≤ r) : Slice Ω E (v r) M :=
    slice (Far.far_subset_exterior hK ha) hh hv hr EventuallyEq.rfl
  have hb : MeasurableSpeed 0 := ⟨measurable_const,fun _ => ⟨le_rfl,zero_le_one⟩⟩
  have h₀ : 1 ≤ t-1 := by linarith
  refine le_trans (c.oneUnit (open_exterior hK _) hE hb (by ring) hx hU
    (hs _ h₀) (hs _ (by linarith)).two ?_ (hS _ h₀ t (by simp))) le_add_self
  intro r hr
  have hr' : r ∈ Icc (1:ℝ) 4 := ⟨h₀.trans hr.1.le,(hr.2.trans ht₄).le⟩
  have p := hs _ hr'.1
  have h₃ := three_le (p.two.add (lift_mem Ω hE 2)) (hd r hr') p.plus
  have hm₃ : MemLp (v r + E) 3 (dx Ω) :=
    (memLp_iff_eLpNorm_of_ne_zero (by norm_num)).mpr
      (h₃.trans_lt (lt_of_le_of_lt le_add_self hU))
  obtain ⟨hf,hbnd⟩ := G_bound (p.stress hx).1 hm₃ (by norm_num)
  exact ⟨hf,hbnd.trans (add_le_add (p.stress hx).2 h₃)⟩

/-- Uniform Lᵠ data for the lifted velocity and the drift-corrected
stress, including membership of the matrix field itself. -/
structure Data (Ω : Set Plane) (E : Field) (v : Flow) (q : ℝ≥0∞) where
  Z : ℝ≥0∞
  U : ℝ≥0∞
  zfin : Z < ⊤
  ufin : U < ⊤
  sol : ∀ t ≥ (2:ℝ), Solenoidal Ω (v t + E)
  z : ∀ t ≥ (2:ℝ), eLpNorm (v t + E) q (dx Ω) ≤ Z
  stress : ∀ t ≥ (2:ℝ), MemLp (G E (v t)) q (dx Ω) ∧ tensorNorm Ω (G E (v t)) q ≤ U

/-- All q in the extended interval [4,∞]. -/
theorem uniform_q (hK : Body K) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : Start h) (hv : WeakSolution (exterior K a) E h 0 v)
    (hx : flowSize (exterior K a) v < ⊤) (hi : Uniform (exterior K a) v 2 ⊤ D)
    (hq : 4 ≤ q) :
    Uniform (exterior K a) v 2 q (qBound (4 * flowSize (exterior K a) v) D q) ∧
    Nonempty (Data (exterior K a) E v q) := by
  let Ω := exterior K a
  let B := qBound (4 * flowSize Ω v) D q
  let Z := B + eLpNorm E q (dx Ω)
  have hD := hi.1
  have hB : B < ⊤ := qBound_finite (by unfold Ω; finiteness) hD hq
  have hZ : Z < ⊤ := ENNReal.add_lt_top.mpr ⟨hB,(lift_mem Ω hE q).eLpNorm_lt_top⟩
  have hq' : 1 ≤ q := le_trans (by norm_num : (1:ℝ≥0∞) ≤ 4) hq
  have p (t : ℝ) (ht : 2 ≤ t) : Slice Ω E (v t) (flowSize Ω v) :=
    slice (Far.far_subset_exterior hK ha) hh hv (by linarith) EventuallyEq.rfl
  have hu (t : ℝ) (ht : 2 ≤ t) : eLpNorm (v t) q (dx Ω) ≤ B :=
    q_le ((p t ht).four_mem hx) (p t ht).four (hi.2 t ht) hq
  have hz (t : ℝ) (ht : 2 ≤ t) : eLpNorm (v t + E) q (dx Ω) ≤ Z :=
    (eLpNorm_add_le hq').trans (add_le_add (hu t ht) le_rfl)
  refine ⟨⟨hB,hu⟩,⟨⟨Z,D*B+Z,hZ,ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top hD hB,hZ⟩,
    fun t ht => (p t ht).sol,hz,?_⟩⟩⟩
  intro t ht
  have hu' := (memLp_iff_eLpNorm_of_pos (zero_lt_one.trans_le hq')).mpr
    ((hu t ht).trans_lt hB)
  have hi' := (memLp_iff_eLpNorm_of_pos (by simp : (0:ℝ≥0∞) < ⊤)).mpr
    ((hi.2 t ht).trans_lt hD)
  obtain ⟨hG,hb⟩ := G_high hE hu' hi' hq'
  exact ⟨hG,hb.trans (add_le_add (mul_le_mul' (hi.2 t ht) (hu t ht)) (hz t ht))⟩

end Finn.Holder
