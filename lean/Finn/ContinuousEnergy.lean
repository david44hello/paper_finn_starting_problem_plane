-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Fields
public import Finn.TimeSup

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.ContinuousEnergy

theorem continuous_max_energy (e : ℝ → ℝ≥0∞)
    (he : ContinuousOn (fun t => (e t).toReal) (Ici 0))
    (hb : ∀ T ≥ 0, (⨆ s ∈ Icc 0 T, e s) < ⊤) :
    ContinuousOn (fun T => (⨆ s ∈ Icc 0 T, e s).toReal) (Ici 0) := by
  apply (Finn.TimeSup.running_sup_continuous (fun s => (e s).toReal) he).congr
  intro T hT
  change 0 ≤ T at hT
  change (⨆ s ∈ Icc 0 T, e s).toReal =
    sSup ((fun s => (e s).toReal) '' Icc 0 T)
  have hc : ContinuousOn (fun s => (e s).toReal) (Icc 0 T) :=
    he.mono (fun _ hs => hs.1)
  have hne : (Icc (0 : ℝ) T).Nonempty := ⟨0, le_rfl, hT⟩
  obtain ⟨r, hr, hmax⟩ := isCompact_Icc.exists_isMaxOn hne hc
  have hle : ∀ s ∈ Icc (0 : ℝ) T, e s ≤ ⨆ t ∈ Icc 0 T, e t := by
    intro s hs
    exact le_iSup_of_le s (le_iSup_of_le hs le_rfl)
  have hfin : ∀ s ∈ Icc (0 : ℝ) T, e s ≠ ⊤ := by
    intro s hs
    exact (lt_of_le_of_lt (hle s hs) (hb T hT)).ne
  have hsup : (⨆ s ∈ Icc 0 T, e s) = e r := by
    refine le_antisymm ?_ (hle r hr)
    refine iSup_le fun s => iSup_le fun hs => ?_
    exact (ENNReal.toReal_le_toReal (hfin s hs) (hfin r hr)).mp (hmax hs)
  have hgreat : IsGreatest ((fun s => (e s).toReal) '' Icc 0 T)
      (e r).toReal := by
    refine ⟨⟨r, hr, rfl⟩, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact hmax hs
  rw [hsup, hgreat.csSup_eq]

end Finn.ContinuousEnergy
