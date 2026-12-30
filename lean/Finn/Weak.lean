-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Ancient
public import Finn.Compact
public import Finn.Adjoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Weak

open _root_.Finn.Compact

def test (g : Field) := SmoothTest ({0}ᶜ : Set Plane) g ∧ ∀ y, divV g y = 0

def dot (u v : Field) : ℝ := ∫ y, inner ℝ (u y) (v y)

/-- z with zero extension minus the global lift. Inside the obstacle this
equals the boundary velocity. -/
def filled (K : Set Plane) (E : Field) (P : Trajectory) (t : ℝ) : Field :=
  (exterior K P.a).indicator (P.z E t) - (P.lam * P.h t) • E

def diff (K : Set Plane) (T : Evolution) (P : Trajectory) (t : ℝ) (g : Field) (τ : ℝ) :=
  adjointExt K T P.a P.h t τ g - freeAdjoint P.h t τ g

def mismatch (K : Set Plane) (T : Evolution) (P : Trajectory) (t : ℝ) (g : Field) (k : ℝ) :=
  ⨆ τ ∈ Icc 0 k, eLpNorm (diff K T P t g τ) (4/3) volume

def source (P : Trajectory) (E : Field) (r : ℝ) : Field :=
  (P.lam * P.h r ^ 2) • Dx 0 E - (P.lam * P.h r) • lap E

def forceTerm (K : Set Plane) (T : Evolution) (P : Trajectory) (t : ℝ) (g : Field) (k : ℝ) :=
  ∫ r in Ioo (t-k) t, pairing (exterior K P.a) (T.divergence P.a P.h t r (P.F r)) g

def defect (K : Set Plane) (T : Evolution) (E : Field) (P : Trajectory)
    (t : ℝ) (g : Field) (k : ℝ) : ℝ :=
  dot ((exterior K P.a).indicator (P.z E (t-k))) (diff K T P t g k) +
    (∫ r in Ioo (t-k) t, dot (source P E r) (diff K T P t g (t-r))) +
    ∫ r in Ioo (t-k) t, dot (P.lam • E) (diff K T P t g (t-r)) ∂P.h.measure

def past (K : Set Plane) (E : Field) (P : Trajectory) (t : ℝ) (g : Field) (k : ℝ) :=
  dot (filled K E P (t-k)) (freeAdjoint P.h t k g)

/-- Subtraction of the two tested Duhamel identities in Lemma 6. -/
def TestedIdentity (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P : Trajectory, P.Solution K T E → ∀ t ∈ P.I, ∀ g, test g →
    tsupport g ⊆ exterior K P.a → ∀ k ≥ 1,
    dot ((exterior K P.a).indicator (P.v t)) g =
      past K E P t g k + forceTerm K T P t g k + defect K T E P t g k

def BoundedPairings (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P t, SequenceData K T E P t → ∀ g, test g →
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ≥ 1, ∃ B : ℝ, 0 ≤ B ∧ ∀ᶠ n in atTop,
      |past K E (P n) (t n) g k| ≤ C * k ^ (-1/4:ℝ) ∧
      |forceTerm K T (P n) (t n) g k| ≤ B * ((P n).Z K).toReal ∧
      |defect K T E (P n) (t n) g k| ≤ B * (mismatch K T (P n) (t n) g k).toReal

def TestLimit (u : ℕ → Field) : Prop :=
  ∀ g, test g → Tendsto (fun n => dot (u n) g) atTop (𝓝 0)

/-- Solenoidal test detection for the zero extensions of the final slices.
The distinction between zero extension and extension by the boundary value
is relevant when using the Helmholtz projection. -/
def Detection (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P t, SequenceData K T E P t → TestLimit (slice K P t) → WeakZero (slice K P t)

variable {K : Set Plane} {T : Evolution} {E : Field}

theorem drive_bounds {P : Trajectory} (hp : P.Admissible) (t : ℝ) : P.h t ∈ Icc 0 1 := by
  rcases hp.2 with hone | ⟨b,hb,_⟩
  · simp [hone]
  have hz : P.h b = 0 := by simpa using hb.2.2.1 0 le_rfl
  have ho : P.h (1+b) = 1 := hb.2.2.2 1 le_rfl
  constructor
  · rcases le_total t b with h|h
    · exact le_of_eq (hb.2.2.1 (t-b) (sub_nonpos.mpr h) |>.symm.trans (by simp))
    · exact hz.symm.le.trans (P.h.mono' h)
  · rcases le_total t (1+b) with h|h
    · exact (P.h.mono' h).trans ho.le
    · have he := hb.2.2.2 (t-b) (by linarith)
      simpa using he.le

theorem testLimit (hK : Body K) (hb : BoundedPairings K T E)
    (hid : TestedIdentity K T E) (hvan : VanishingBody K T)
    {P : ℕ → Trajectory} {t : ℕ → ℝ} (hd : SequenceData K T E P t) :
    TestLimit (slice K P t) := by
  intro g hg
  obtain ⟨C,hC,hk⟩ := hb P t hd g hg
  refine ancient_zero _ C hC ?_
  intro k hk1
  obtain ⟨B,_,hB⟩ := hk k hk1
  have herr : Tendsto (fun n => mismatch K T (P n) (t n) g k) atTop (𝓝 0) :=
    hvan (fun n => (P n).a) (fun n => (P n).h) t g k
      ⟨hd.shrink,fun n => ⟨(P n).h.mono',drive_bounds (hd.solution n).2.2.1⟩,
        hg.1,hg.2,lt_of_lt_of_le zero_lt_one hk1⟩
  have hex : ∀ᶠ n in atTop, tsupport g ⊆ exterior K (P n).a :=
    (tendsto_nhds_of_tendsto_nhdsWithin hd.shrink).eventually
      (Adjoint.eventually_exterior hK hg.1)
  refine ⟨fun n => B * ((P n).Z K).toReal + B * (mismatch K T (P n) (t n) g k).toReal, ?_, ?_⟩
  · simpa using ((ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp hd.vanish).const_mul B).add
      ((ENNReal.tendsto_toReal ENNReal.zero_ne_top |>.comp herr).const_mul B)
  · filter_upwards [hex,hB] with n hn h
    unfold slice
    rw [hid _ (hd.solution n) _ (hd.times n) _ hg hn k hk1, ← add_assoc]
    exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add h.1 h.2.1)) h.2.2)

theorem lemma6 (hK : Body K) (hb : BoundedPairings K T E)
    (hid : TestedIdentity K T E) (hvan : VanishingBody K T) (hdet : Detection K T E)
    (h8 : ∀ P t, SequenceData K T E P t → UniformEight K P t)
    (hc : ∀ P t, SequenceData K T E P t → AnnularCompact (slice K P t)) :
    CompactEstimate K T E :=
  compactEstimate h8 hc (fun P t hd => hdet P t hd (testLimit hK hb hid hvan hd))

end Finn.Weak
