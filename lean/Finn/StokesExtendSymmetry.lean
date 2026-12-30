-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.ClassicalData
public import Finn.GraphVelocity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesExtendSymmetry

open ClassicalData FixedDomain VolterraSpace

variable {K Ω : Set Plane} {D : FixedDomain.Data} {a t : ℝ} {f g : Field}

local instance : Fact (1 ≤ ENNReal.ofReal 2) := exponent_fact one_lt_two

private theorem approximate (hd : DualMild.Density Ω) (hf : Good Ω 2 f) :
    ∃ u : ℕ → Field, (∀ n, DualMild.Probe Ω (u n)) ∧
      ∃ hu : ∀ n, Good Ω 2 (u n),
        Tendsto (fun n => (hu n).1.toLp (u n)) atTop (𝓝 (hf.1.toLp f)) := by
  obtain ⟨u, htest, hl⟩ := hd f (by
    simpa only [Good, Datum, ENNReal.ofReal_ofNat] using hf)
  have hu (n) : Good Ω 2 (u n) := by
    simpa only [Good, Datum, ENNReal.ofReal_ofNat] using
      Geometry.datum_of_smoothTest (htest n).1 (htest n).2
  refine ⟨u, htest, hu, (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' u (fun n => (hu n).1) f hf.1).mpr ?_⟩
  simpa only [ENNReal.ofReal_ofNat] using hl

/-- On solenoidal inputs the bounded projected operator represents the raw
Stokes velocity. Thus both arguments of the pairing can vary together. -/
private theorem solenoidal (I : Inputs K D.raw D.projection a 2)
    (L : VolterraRestart.Laws K D.raw D.projection a 2)
    (hd : DualMild.Density (exterior K a)) (ht : 0 < t)
    (htest : ∀ u v, DualMild.Probe (exterior K a) u → DualMild.Probe (exterior K a) v →
      pairing (exterior K a) (D.stokesAt a t u) v =
        pairing (exterior K a) u (D.stokesAt a t v))
    (hf : Good (exterior K a) 2 f) (hg : Good (exterior K a) 2 g) :
    pairing (exterior K a) (D.stokesAt a t f) g =
      pairing (exterior K a) f (D.stokesAt a t g) := by
  let Ω := exterior K a
  let B := DuhamelPair.bilinear Ω Real.HolderConjugate.two_two
  let S := I.op false 0 t
  have rep {w : Field} (hw : Good Ω 2 w) :
      ⇑(S (hw.1.toLp w)) =ᵐ[dx Ω] D.stokesAt a t w := by
    have he := (I.op_ae ht false 0 (hw.1.toLp w)).trans
      (L.projected t ht w _ hw hw.1.coeFn_toLp false 0)
    change ⇑(S (hw.1.toLp w)) =ᵐ[dx Ω] D.stokesAt a (t-0) w at he
    rwa [sub_zero] at he
  have eq {u v : Field} (hu : Good Ω 2 u) (hv : Good Ω 2 v) :
      B (S (hu.1.toLp u)) (hv.1.toLp v) = pairing Ω (D.stokesAt a t u) v :=
    DuhamelPair.pair_eq Real.HolderConjugate.two_two (rep hu) hv.1.coeFn_toLp
  have hc : Continuous (fun z : X Ω 2 × X Ω 2 => B (S z.1) z.2) :=
    (B.continuous.comp (S.continuous.comp continuous_fst)).clm_apply continuous_snd
  obtain ⟨u, htu, hu, lu⟩ := approximate hd hf
  obtain ⟨v, htv, hv, lv⟩ := approximate hd hg
  have hl := (hc.tendsto _).comp (lu.prodMk_nhds lv)
  have hr := (hc.tendsto _).comp (lv.prodMk_nhds lu)
  have he (n : ℕ) : pairing Ω (D.stokesAt a t (u n)) (v n) =
      pairing Ω (D.stokesAt a t (v n)) (u n) :=
    (htest _ _ (htu n) (htv n)).trans (DualMild.pairing_comm _ _ _)
  rw [DualMild.pairing_comm _ f, ← eq hf hg, ← eq hg hf]
  exact tendsto_nhds_unique (hl.congr fun n =>
    (eq (hu n) (hv n)).trans ((he n).trans (eq (hv n) (hu n)).symm)) hr

/-- Extend symmetry on compact solenoidal probes to the projected
velocity on the entire Hilbert space at every positive lag. -/
theorem full {K : Set Plane} {D : FixedDomain.Data} (H : ClassicalData.BaseVelocity K D)
    (hp : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, MemLp f 2 (dx (exterior K a)) →
      ∀ g, Datum (exterior K a) g →
        pairing (exterior K a) (D.projection a f) g = pairing (exterior K a) f g)
    (htest : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ t > 0, ∀ f g,
      DualMild.Probe (exterior K a) f → DualMild.Probe (exterior K a) g →
        pairing (exterior K a) (D.stokesAt a t f) g =
          pairing (exterior K a) f (D.stokesAt a t g)) : ClassicalData.Reciprocity K D := by
  have hscale : StokesScaling K D.raw D.stokes := by
    intro a ha s t _ q _ f _ _ y _
    simp only [pull, Data.raw, Data.stokesAt, inv_smul_smul₀ ha.1.ne']
  have hs := uniform_stokes H.body hscale H.estimates
  have hP := uniform_projection (D.projectionScaling H.body H.normal) H.bound
  intro a ha t ht f g Ω hf hg
  have I := H.low.inputs hs hP ha one_lt_two le_rfl
  have L := H.restart a ha 2 one_lt_two le_rfl
  have proj {w : Field} (hw : MemLp w 2 (dx Ω)) : Good Ω 2 (D.projection a w) := by
    obtain ⟨_, _, hb⟩ := hP 2 one_lt_two
    obtain ⟨hm, hn, _⟩ := hb a ha w (by simpa only [ENNReal.ofReal_ofNat] using hw)
    exact ⟨hm, hn⟩
  have out {w : Field} (hw : MemLp w 2 (dx Ω)) : Datum Ω (vel D a t w) := by
    constructor
    · simpa only [Window.component, Bool.false_eq_true, ↓reduceIte, Data.raw, sub_zero,
        ENNReal.ofReal_ofNat, vel] using component_mem hs one_lt_two le_rfl ha (proj hw) ht false 0
    · simpa only [Data.raw, sub_zero, vel] using L.solenoidal t ht _ (proj hw)
  calc
    pairing Ω (vel D a t f) g = pairing Ω g (vel D a t f) := DualMild.pairing_comm _ _ _
    _ = pairing Ω (D.projection a g) (vel D a t f) := (hp a ha g hg _ (out hf)).symm
    _ = pairing Ω (vel D a t f) (D.projection a g) := DualMild.pairing_comm _ _ _
    _ = pairing Ω (D.projection a f) (vel D a t g) :=
      solenoidal I L (GraphApprox.velocity H.body ha.1) ht (htest a ha t ht) (proj hf) (proj hg)
    _ = pairing Ω f (vel D a t g) := hp a ha f hf _ (out hg)

end Finn.StokesExtendSymmetry
