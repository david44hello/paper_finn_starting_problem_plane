-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution
public import Finn.Vanish
public import Finn.Geometry
public import Finn.AdjointFree
public import Finn.AdjointCompact

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal

namespace Finn.Adjoint

variable {K : Set Plane} {T : Evolution} {g : Field} {k : ℝ}

/-- A test away from the origin misses every sufficiently small dilation of
the body. Compactness makes the choice of scale uniform over the body. -/
theorem eventually_exterior (hK : Body K) (hg : SmoothTest {0}ᶜ g) :
    ∀ᶠ a : ℝ in 𝓝 0, tsupport g ⊆ exterior K a := by
  have h0 : (0 : Plane) ∉ tsupport g := fun h => hg.2.2 h rfl
  let U := (fun p : ℝ × Plane => p.1 • p.2) ⁻¹' (tsupport g)ᶜ
  have hU : IsOpen U :=
    (isClosed_tsupport g).isOpen_compl.preimage (continuous_fst.smul continuous_snd)
  have hsub : {(0 : ℝ)} ×ˢ K ⊆ U := by
    rintro ⟨a, y⟩ ⟨ha, _⟩
    change a • y ∉ tsupport g
    rw [show a = 0 from ha, zero_smul]
    exact h0
  obtain ⟨u, v, hu, _, hu0, hKv, huv⟩ :=
    generalized_tube_lemma isCompact_singleton hK.2.2.1 hU hsub
  filter_upwards [hu.mem_nhds (hu0 rfl)] with a ha x hx
  rintro ⟨y, hy, rfl⟩
  exact huv (show (a, y) ∈ u ×ˢ v from ⟨ha, hKv hy⟩) hx

/-- Initial data for the adjoint on its domain, only on smooth solenoidal tests.
No value is prescribed inside the body. -/
def Diagonal (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0 : ℝ) (1/4), ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ g : Field,
    SmoothTest (exterior K a) g → (∀ y, divV g y = 0) →
    T.adjoint a h t t g =ᵐ[dx (exterior K a)] g

/-- Extension by zero transports every restricted norm to the plane. -/
theorem norm_adjointExt (hK : Body K) (a : ℝ) (h : Speed) (t τ : ℝ) (g : Field)
    (p : ℝ≥0∞) :
    eLpNorm (adjointExt K T a h t τ g) p volume =
      eLpNorm (T.adjoint a h t (t-τ) g) p (dx (exterior K a)) := by
  have hc : Continuous (fun y : Plane => a • y) := by fun_prop
  have hm : MeasurableSet (exterior K a) :=
    (hK.2.2.1.image hc).isClosed.measurableSet.compl
  exact eLpNorm_indicator_eq_eLpNorm_restrict hm.nullMeasurableSet

/-- Lemma 2 with equal exponents gives one bound for all admissible scales,
drifts and observation times. The diagonal supplies just the endpoint τ = 0. -/
theorem exterior_bound_ofReal (hK : Body K) (hw : Window K T) (hd : Diagonal K T)
    (hk : 0 < k) (hg : SmoothTest {0}ᶜ g) (hdiv : ∀ y, divV g y = 0)
    (q : ℝ) (hq : 1 < q) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), tsupport g ⊆ exterior K a →
      ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ τ ∈ Icc (0 : ℝ) k,
        eLpNorm (adjointExt K T a h t τ g) (ENNReal.ofReal q) volume ≤ C := by
  let p := ENNReal.ofReal q
  obtain ⟨A, _, hA⟩ := hw k hk q hq p le_rfl
  have hgLp : MemLp g p volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  refine ⟨max (eLpNorm g p volume) (ENNReal.ofReal A * eLpNorm g p volume),
    max_lt hgLp.eLpNorm_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hgLp.eLpNorm_lt_top),
    ?_⟩
  intro a ha hs h hh t τ hτ
  have hgΩ : SmoothTest (exterior K a) g := ⟨hg.1, hg.2.1, hs⟩
  have hle : eLpNorm g p (dx (exterior K a)) ≤ eLpNorm g p volume :=
    eLpNorm_mono_measure g Measure.restrict_le_self
  rw [norm_adjointExt hK]
  rcases hτ.1.eq_or_lt with heq | hpos
  · subst τ
    rw [sub_zero, eLpNorm_congr_ae (hd a ha h hh t g hgΩ hdiv)]
    exact le_max_of_le_left hle
  · have htime : t - (t - τ) ∈ Ioc 0 k := by
      rw [sub_sub_cancel]
      exact ⟨hpos, hτ.2⟩
    have hsol := (Geometry.datum_of_smoothTest hgΩ hdiv).2
    have hb := ((hA a ha h hh (t-τ) t htime).1 g (hgLp.restrict _) hsol).2
    have hdecay : decay (t - (t - τ)) q p 0 = 1 := by
      simp [decay, p, ENNReal.toReal_ofReal (zero_le_one.trans hq.le), one_div]
    rw [hdecay, mul_one] at hb
    exact le_max_of_le_right (hb.trans (mul_le_mul_right hle _))

/-- The specific uniform bound used for interpolation in Lemma 3. -/
theorem exterior_bound (hK : Body K) (hw : Window K T) (hd : Diagonal K T)
    (hk : 0 < k) (hg : SmoothTest {0}ᶜ g) (hdiv : ∀ y, divV g y = 0) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ a ∈ Ioc (0 : ℝ) (1/4), tsupport g ⊆ exterior K a →
      ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ τ ∈ Icc (0 : ℝ) k,
        eLpNorm (adjointExt K T a h t τ g) (6/5) volume ≤ C := by
  have hq : ENNReal.ofReal (6/5) = 6/5 := by
    apply (ENNReal.toReal_eq_toReal_iff' (by finiteness) (by finiteness)).mp
    norm_num
  rw [← hq]
  exact exterior_bound_ofReal hK hw hd hk hg hdiv _ (by norm_num)

/-- The classical uniform bound for the translated free heat flow. -/
def FreeBound : Prop :=
  ∀ g : Field, SmoothTest {0}ᶜ g → ∀ k : ℝ, 0 < k →
    ∃ C : ℝ≥0∞, C < ⊤ ∧ ∀ h, MeasurableSpeed h → ∀ t : ℝ, ∀ τ ∈ Icc (0 : ℝ) k,
      eLpNorm (freeAdjoint h t τ g) (6/5) volume ≤ C

theorem freeBound : FreeBound := by
  intro g hg k _
  have hp : (1 : ℝ≥0∞) ≤ 6/5 := by
    apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
    norm_num
  have hm : MemLp g (6/5) volume := hg.1.continuous.memLp_of_hasCompactSupport hg.2.1
  exact ⟨_, hm.eLpNorm_lt_top, fun h _ t _ hτ =>
    freeAdjoint_le hg.1.continuous h t hτ.1 hp (by finiteness)⟩

/-- Compactness input of Lemma 3, only for scales on which the
test already lies in the fluid. For every sampled subsequence this asks for
a further extraction with exterior weak and free strong convergence to a
common L² limit, energy balances and a lower bound on limiting dissipation. -/
def AdjointEnergyCompact (K : Set Plane) (T : Evolution) : Prop :=
  ∀ (a : ℕ → ℝ) (h : ℕ → Speed) (t : ℕ → ℝ) g k, AdjointData a h g k →
    (∀ n, a n ∈ Ioc (0 : ℝ) (1/4) ∧ tsupport g ⊆ exterior K (a n)) →
    Vanish.EnergyCompact
      (fun n τ => adjointExt K T (a n) (h n) (t n) τ g)
      (fun n τ => freeAdjoint (h n) (t n) τ g) k

/-- PDE input after extracting weak exterior and strong free L² limits.
Identify these limits and, on a further subsequence, supply the two energy
identities and lower semicontinuity of the dissipations. Here `d` and `D`
denote twice the dissipations, and the initial energy is fixed by `g`. -/
def LimitEnergy (K : Set Plane) (T : Evolution) : Prop :=
  ∀ (a : ℕ → ℝ) (h : ℕ → Speed) (t : ℕ → ℝ) g k, AdjointData a h g k →
    (∀ n, a n ∈ Ioc (0 : ℝ) (1/4) ∧ tsupport g ⊆ exterior K (a n)) →
    ∀ (τ : ℕ → Icc (0 : ℝ) k) (x x₀ : ℕ → Vanish.L2Plane) (u v : Vanish.L2Plane),
      (∀ n, ⇑(x n) =ᵐ[volume] adjointExt K T (a n) (h n) (t n) (τ n) g) →
      (∀ n, ⇑(x₀ n) =ᵐ[volume] freeAdjoint (h n) (t n) (τ n) g) →
      (∀ y : Vanish.L2Plane, Tendsto (fun n => inner ℝ (x n) y) atTop (𝓝 (inner ℝ u y))) →
      Tendsto x₀ atTop (𝓝 v) →
      u = v ∧ ∃ s : ℕ → ℕ, StrictMono s ∧ ∃ (d : ℕ → ℝ≥0) (D : ℝ≥0),
        (∀ j, ‖x (s j)‖ ^ 2 + (d j : ℝ) = (eLpNorm g 2 volume).toReal ^ 2) ∧
        ‖v‖ ^ 2 + (D : ℝ) = (eLpNorm g 2 volume).toReal ^ 2 ∧
        (∀ ε : ℝ, 0 < ε → ∀ᶠ j in atTop, (D : ℝ) - ε ≤ (d j : ℝ))

/-- The two L² extractions come from Gaussian averaging and Lemma 2 at q = 2.
The residual `LimitEnergy` concerns only already convergent samples. -/
theorem adjointEnergyCompact (hK : Body K) (hw : Window K T)
    (hd : Diagonal K T) (hl : LimitEnergy K T) : AdjointEnergyCompact K T := by
  rintro a h t g k ⟨ha, hh, hg, hdiv, hk⟩ hvalid n hn τ
  obtain ⟨s, hs, x₀, v, hx₀, hv⟩ :=
    free_subseq (h := h ∘ n) (fun j => hh (n j)) (t ∘ n) τ hg.1.continuous hg.2.1
  obtain ⟨C, hC, hb⟩ := exterior_bound_ofReal hK hw hd hk hg hdiv 2 (by norm_num)
  norm_num only [ENNReal.ofReal_ofNat] at hb
  have hspeed (i : ℕ) : MeasurableSpeed (h i) := ⟨(hh i).1.measurable, (hh i).2⟩
  have hb' (j : ℕ) :
      eLpNorm (adjointExt K T (a (n (s j))) (h (n (s j))) (t (n (s j))) (τ (s j)) g)
        2 volume ≤ C :=
    hb _ (hvalid _).1 (hvalid _).2 _ (hspeed _) _ _ (τ (s j)).property
  obtain ⟨r, hr, x, u, hx, hu⟩ := weak_subseq hC hb'
  let m := n ∘ s ∘ r
  have hm : StrictMono m := hn.comp (hs.comp hr)
  have hdata : AdjointData (a ∘ m) (h ∘ m) g k :=
    ⟨ha.comp hm.tendsto_atTop, fun i => hh (m i), hg, hdiv, hk⟩
  obtain ⟨heq, p, hp, d, D, he, he₀, hlsc⟩ :=
    hl _ _ (t ∘ m) g k hdata (fun i => hvalid (m i)) (τ ∘ s ∘ r) x (x₀ ∘ r) u v
      hx (fun i => hx₀ (r i)) hu (hv.comp hr.tendsto_atTop)
  subst v
  exact ⟨s ∘ r ∘ p, hs.comp (hr.comp hp), x ∘ p, x₀ ∘ r ∘ p, u, fun j => (d j : ℝ),
    D, (eLpNorm g 2 volume).toReal ^ 2, fun j => hx (p j), fun j => hx₀ (r (p j)),
    he, he₀, fun y => (hu y).comp hp.tendsto_atTop, hlsc,
    hv.comp (hr.comp hp).tendsto_atTop⟩

/-- Conditional Lemma 3. Passage to a tail takes place before invoking either
the window estimate or the energy compactness hypothesis. -/
theorem vanishingBody_of_freeBound (hK : Body K) (hw : Window K T)
    (hd : Diagonal K T) (hf : FreeBound) (hc : AdjointEnergyCompact K T) :
    VanishingBody K T := by
  rintro a h t g k ⟨ha, hh, hg, hdiv, hk⟩
  have hvalid : ∀ᶠ n in atTop, a n ∈ Ioc (0 : ℝ) (1/4) ∧
      tsupport g ⊆ exterior K (a n) :=
    (ha.eventually (Ioc_mem_nhdsGT (by norm_num : (0 : ℝ) < 1/4))).and
      (ha.mono_right nhdsWithin_le_nhds |>.eventually (eventually_exterior hK hg))
  obtain ⟨N, hN⟩ := eventually_atTop.1 hvalid
  have htail (n : ℕ) := hN (n + N) (Nat.le_add_left N n)
  have hdata : AdjointData (fun n => a (n+N)) (fun n => h (n+N)) g k :=
    ⟨ha.comp (tendsto_add_atTop_nat N), fun n => hh (n+N), hg, hdiv, hk⟩
  have hspeed (n : ℕ) : MeasurableSpeed (h n) := ⟨(hh n).1.measurable, (hh n).2⟩
  obtain ⟨C, hC, hb⟩ := exterior_bound hK hw hd hk hg hdiv
  obtain ⟨C₀, hC₀, hb₀⟩ := hf g hg k hk
  apply (tendsto_add_atTop_iff_nat N).mp
  refine Vanish.tendsto_sup hk (max_lt hC hC₀) ?_ ?_
    (hc _ _ (fun n => t (n+N)) g k hdata htail)
  · intro n τ hτ
    exact le_max_of_le_left
      (hb _ (htail n).1 (htail n).2 _ (hspeed (n+N)) _ τ hτ)
  · intro n τ hτ
    exact le_max_of_le_right (hb₀ _ (hspeed (n+N)) _ τ hτ)

/-- Lemma 3 conditional on Lemma 2, the adjoint initial condition and
the weak compactness and energy input. The free bound is proved above. -/
theorem vanishingBody (hK : Body K) (hw : Window K T)
    (hd : Diagonal K T) (hc : AdjointEnergyCompact K T) :
    VanishingBody K T :=
  vanishingBody_of_freeBound hK hw hd freeBound hc

/-- Lemma 3 with subsequence compactness proved and only the identification
and energy step left beyond the window and diagonal assumptions. -/
theorem vanishingBody_of_limitEnergy (hK : Body K) (hw : Window K T)
    (hd : Diagonal K T) (hl : LimitEnergy K T) : VanishingBody K T :=
  vanishingBody hK hw hd (adjointEnergyCompact hK hw hd hl)

end Finn.Adjoint
