-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Cluster
public import Finn.LocalLimit
public import Finn.Rigidity
public import Finn.RestContraction

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn

/-- Extraction for time translates in Section 5. The locally convergent
representatives are chosen after the times. Values at spatial null sets
in a given weak solution impose no pointwise conditions. -/
def TranslateCompactness (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ v, WeakSolution (exterior K a) E h 0 v →
    ∀ M : ℝ, 0 ≤ M → flowSize (exterior K a) v ≤ ENNReal.ofReal M →
    ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Tendsto t atTop atTop →
      ∃ (σ : ℕ → ℕ) (u : Flow) (w : ℕ → Field), StrictMono σ ∧ Entire K T E a u ∧
        BoundedContinuous (exterior K a) (u 0) ∧
        (∀ n, v (t (σ n)) =ᵐ[dx (exterior K a)] w n) ∧
        flowSize (exterior K a) u ≤ ENNReal.ofReal M ∧
        LocalLimit.Local (exterior K a) w (u 0)

/-- The limit of the same translates also retains the no-slip condition
and decays at infinity. -/
def BoundaryCompactness (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ v, WeakSolution (exterior K a) E h 0 v →
    ∀ M : ℝ, 0 ≤ M → flowSize (exterior K a) v ≤ ENNReal.ofReal M →
    ∀ t : ℕ → ℝ, (∀ n, 0 ≤ t n) → Tendsto t atTop atTop →
      ∃ (σ : ℕ → ℕ) (u : Flow) (w : ℕ → Field), StrictMono σ ∧ Entire K T E a u ∧
        BoundedContinuous (exterior K a) (u 0) ∧
        (∀ y ∈ frontier (exterior K a), u 0 y = -e₁) ∧
        Tendsto (u 0) (comap radius atTop) (𝓝 0) ∧
        (∀ n, v (t (σ n)) =ᵐ[dx (exterior K a)] w n) ∧
        flowSize (exterior K a) u ≤ ENNReal.ofReal M ∧
        LocalLimit.Local (exterior K a) w (u 0)

/-- The construction and local compactness inputs for one fixed lift. -/
structure RestInputs (K : Set Plane) (T : Evolution) (E : Field) : Prop where
  linear : RestEnergy.Inputs K T E
  compact : BoundaryCompactness K T E
  difference : DifferenceLaw K T E
  translation : TranslationLaw K T E
  identify : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ u, Entire K T E a u →
    BoundedContinuous (exterior K a) (u 0) → (∀ y ∈ frontier (exterior K a), u 0 y = -e₁) →
    Tendsto (u 0) (comap radius atTop) (𝓝 0) →
    (∀ t, u t =ᵐ[dx (exterior K a)] u 0) → SmoothStationary (exterior K a) (u 0)
  slices : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ v, WeakSolution (exterior K a) E h 0 v →
    flowSize (exterior K a) v < ⊤ →
    ∃ t : ℕ → ℝ, (∀ n, 0 ≤ t n) ∧ Tendsto t atTop atTop ∧
      ∀ σ : ℕ → ℕ, ∀ U : Field, SmoothStationary (exterior K a) U →
      Tendsto (fun n => eLpNorm (v (t (σ n)) - U) ⊤ (dx (exterior K a))) atTop (𝓝 0) →
      Steady (exterior K a) U

section
variable {K : Set Plane} {T : Evolution} {E : Field} {a e C : ℝ}
  (hK : Body K) (ha : a ∈ Ioc (0:ℝ) (1/4))
  (hC : 0 < C) (he : 0 ≤ e) (hsmall : 4 * C * e < 1)
  (hb : LinearBound K T E a C e) (hp : RestInputs K T E)

include hK ha hC he hsmall hb hp in
theorem cluster_smooth {h : Speed} (hh : Start h) {v : Flow}
    (hv : WeakSolution (exterior K a) E h 0 v)
    (hX : flowSize (exterior K a) v ≤ ENNReal.ofReal (2*e))
    (t : ℕ → ℝ) (ht : ∀ n, 0 ≤ t n) (ht' : Tendsto t atTop atTop) :
    ∃ (σ : ℕ → ℕ) (u : Flow), StrictMono σ ∧ Entire K T E a u ∧
      SmoothStationary (exterior K a) (u 0) ∧
      flowSize (exterior K a) u ≤ ENNReal.ofReal (2*e) ∧
      Tendsto (fun n => eLpNorm (v (t (σ n)) - u 0) ⊤ (dx (exterior K a))) atTop (𝓝 0) := by
  have hM : 0 ≤ 2*e := by positivity
  obtain ⟨σ,u,w,hσ,hu,hreg,htrace,hdecay,hrep,hXu,hloc⟩ := hp.compact a ha h hh v hv _ hM hX t ht ht'
  have hstat := Rigidity.stationary hK ha hC he hsmall hb hp.difference hp.translation hu hXu
  have hU := hp.identify a ha u hu hreg htrace hdecay hstat
  refine ⟨σ,u,hσ,hu,hU,hXu,?_⟩
  have hlim := LocalLimit.uniform hM (fun n =>
    (LocalLimit.sizeX_congr (Far.far_subset_exterior hK ha) (hrep n)).symm.le.trans
      (size_at hX (t (σ n)))) (size_at hXu 0)
    (fun n => (hv.1.1 _ (ht (σ n))).aestronglyMeasurable.congr (hrep n)) (hu.2 0).restrict hloc
  refine hlim.congr' (Eventually.of_forall fun n => eLpNorm_congr_ae ?_)
  filter_upwards [hrep n] with y hy
  simp only [Pi.sub_apply, hy]

include hK ha hC he hsmall hb hp in
theorem rest_for_scale (hinv : LiftInvariant K) (hE : Lift E)
    (huniq : ∀ U V, Steady (exterior K a) U → Steady (exterior K a) V →
      V =ᵐ[dx (exterior K a)] U) :
    ∃ U, Steady (exterior K a) U ∧ sizeX (exterior K a) U ≤ ENNReal.ofReal (2*e) ∧
      (∀ V, Steady (exterior K a) V → V =ᵐ[dx (exterior K a)] U) ∧
      ∀ E', Lift E' → ∀ h, Start h →
        ∃ v, WeakSolution (exterior K a) E' h 0 v ∧ UniformLimit (exterior K a) v U ∧
          ∀ t ≥ 0, sizeX (exterior K a) (v t) ≤ ENNReal.ofReal (2*e) := by
  have hex := RestEnergy.small_rest hK hE hp.linear ha hC he hsmall hb
  obtain ⟨w,hw,hXw⟩ := hex _ Geometry.start_ramp
  obtain ⟨d,hd,hd',hgrad⟩ := hp.slices a ha _ Geometry.start_ramp w hw
    (hXw.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨τ,u,_,hu,hs,hXu,hl⟩ := cluster_smooth hK ha hC he hsmall hb hp Geometry.start_ramp hw hXw
    d hd hd'
  let U := u 0
  have hU := hgrad τ U hs hl
  refine ⟨U,hU,size_at hXu 0,fun V => huniq U V hU,?_⟩
  intro E' hE' h hh
  obtain ⟨v,hv,hX⟩ := hex h hh
  refine ⟨v,hinv a ha E E' hE hE' h hh v hv,?_,fun t _ => size_at hX t⟩
  refine ENNReal.tendsto_nhds_zero.mpr fun δ hδ => ?_
  by_contra hbad
  have hfreq : ∃ᶠ t in atTop, δ < eLpNorm (v t - U) ⊤ (dx (exterior K a)) := by
    simpa [Filter.Frequently] using hbad
  choose t ht hbad' using fun n : ℕ => frequently_atTop.mp hfreq (n:ℝ)
  have ht' := tendsto_atTop_mono ht tendsto_natCast_atTop_atTop
  obtain ⟨σ,z,_,hz,_,hXz,hlim⟩ := cluster_smooth hK ha hC he hsmall hb hp hh hv hX t
    (fun n => (Nat.cast_nonneg n).trans (ht n)) ht'
  obtain ⟨n,hn⟩ := (ENNReal.tendsto_nhds_zero.mp hlim δ hδ).exists
  let V := z 0
  have heq : V =ᵐ[dx (exterior K a)] U :=
    Rigidity.unique hK ha hC he hsmall hb hp.difference hz hu hXz hXu 0
  have hcongr : v (t (σ n)) - V =ᵐ[dx (exterior K a)] v (t (σ n)) - U := by
    filter_upwards [heq] with y hy
    simp only [Pi.sub_apply, hy]
  exact (hbad' (σ n)).not_ge ((eLpNorm_congr_ae hcongr).symm.le.trans hn)

end

theorem rest_of_linear {K : Set Plane} {T : Evolution} {E : Field}
    (hK : Body K) (hE : Lift E) (hinv : LiftInvariant K) (hkr : KorobkovRen K)
    (hp : RestInputs K T E) (hl : LinearEstimate K T E) : FromRest K := by
  obtain ⟨a₁,C,ε,ha₁,hC,hε,ht,hbound⟩ := hl
  obtain ⟨r,hr,huniq⟩ := hkr
  have hsm : ∀ᶠ a in 𝓝[>] (0:ℝ), 4*C*ε a < 1 :=
    (ht.const_mul (4*C)).eventually (gt_mem_nhds (by simp))
  obtain ⟨s,hs,hsmall⟩ := (nhdsGT_basis_Ioc (0:ℝ)).mem_iff.mp hsm
  refine ⟨min (min a₁ r) (min s (1/4)), fun a => 2 * ε a,
    lt_min (lt_min ha₁ hr) (lt_min hs (by norm_num)),
    (min_le_right _ _).trans (min_le_right _ _), ?_, ?_⟩
  · simpa only [mul_zero] using ht.const_mul 2
  intro a ha
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp ha.2
  obtain ⟨h₃,h₄⟩ := le_min_iff.mp h₁
  obtain ⟨h₅,h₆⟩ := le_min_iff.mp h₂
  have hb : LinearBound K T E a C (ε a) := by
    rintro P hP rfl
    exact hbound P hP h₃
  exact ⟨mul_nonneg (by norm_num) (hε a), rest_for_scale hK ⟨ha.1,h₆⟩ hC (hε a)
    (hsmall (show a ∈ Ioc 0 s from ⟨ha.1,h₅⟩)) hb hp hinv hE (huniq a ⟨ha.1,h₄⟩)⟩

/-- Theorem 1 from the linear estimates, late-time energy slices,
compactness and the perturbation argument assembled in Chain. -/
theorem theorem1_of_estimates {K : Set Plane} {T : Evolution} {E : Field}
    (hK : Body K) (hE : Lift E) (hinv : LiftInvariant K) (hkr : KorobkovRen K)
    (hp : RestInputs K T E) (hl : LinearEstimate K T E) (hu : WeakUniqueness K)
    (hst : SpaceTimeEstimate K) (hpert : PerturbationStep K) : StartingProblem K :=
  starting_of_rest (rest_of_linear hK hE hinv hkr hp hl) hu hst hpert

end Finn
