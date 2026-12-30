-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.PlaneODE
public import Finn.WholeLinear
public import Finn.WholeEnergy

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.PlaneForce

open FarSource Vorticity

/-! The two instances of the scalar argument on a finite strip. -/

variable {s t T : ℝ} {h : Speed} {w : Flow} {c : Coefficients} {I : Set ℝ}

theorem linear (hd : WholeLinear.Data I h w c) (ht : t ∈ I) (hs : s < t) :
    Problem s t 4 3 h w c := by
  have hsub : Icc s t ⊆ I := by
    rcases hd.interval with hi|⟨b,hi⟩ <;> rw [hi] at ht ⊢
    · exact subset_univ _
    · exact fun _ h => lt_of_le_of_lt h.2 ht
  have hj : Ioo s t ⊆ I := Ioo_subset_Icc_self.trans hsub
  have hle : Ioo s t ⊆ Iic t := fun _ hr => hr.2.le
  refine ⟨hs,by norm_num,hd.speed.1,fun r => (abs_of_nonneg (hd.speed.2 r).1).trans_le
    (hd.speed.2 r).2,fun r hr => (hd.velocity r (hsub hr)).1,?_,?_,?_,?_⟩
  · refine lt_of_le_of_lt ?_ (hd.bounded t)
    exact iSup₂_le fun r hr => le_biSup (fun u => eLpNorm (w u) 4 volume)
      (show r ∈ I ∩ Iic t from ⟨hsub hr,hr.2⟩)
  · intro g hg
    exact (hd.trace g hg).mono hsub
  · obtain ⟨M,hM,h₁,h₂⟩ := hd.coefficients t ht
    obtain ⟨N,hN,hf⟩ := hd.force
    refine ⟨by norm_num,by norm_num,?_,?_,?_⟩
    · intro i
      refine CurlFlow.mem_of_uniform measure_Ioo_lt_top (by norm_num) (by norm_num)
        hM (CurlFlow.joint_mono hj (hd.fields.first i)) ?_
      exact (ae_restrict_of_ae_restrict_of_subset hle h₁).mono fun _ hr => (hr i).le
    · intro i j
      refine CurlFlow.mem_of_uniform measure_Ioo_lt_top (by norm_num) (by norm_num)
        hM (CurlFlow.joint_mono hj (hd.fields.second i j)) ?_
      exact ae_restrict_of_forall_mem measurableSet_Ioo fun _ hr => (h₂ _ hr.2.le i j).le
    · exact CurlFlow.mem_of_uniform measure_Ioo_lt_top (by norm_num) (by norm_num)
        hN (CurlFlow.joint_mono hj hd.fields.force) (ae_restrict_of_ae_restrict_of_subset hj hf)
  · intro φ hφ
    exact hd.equation φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (prod_mono_left hj)⟩

theorem energy (hd : WholeEnergy.Data T h w c) (ht : t ∈ Ioo 0 T) :
    Problem 0 t 2 2 h w c := by
  have hsub : Icc 0 t ⊆ Icc 0 T := Icc_subset_Icc_right ht.2.le
  have hj : Ioo 0 t ⊆ Ioo 0 T := Ioo_subset_Ioo_right ht.2.le
  have hμ : strip 0 t ≤ FarSource.cylinder T :=
    Measure.prod_mono (Measure.restrict_mono_set _ hj) le_rfl
  refine ⟨ht.1,one_le_two,hd.start.1,?_,fun r hr => (hd.velocity r (hsub hr)).1,?_,
    fun g hg => (hd.trace g hg).mono hsub,?_,?_⟩
  · intro r
    have hb := ShiftDrift.start_range hd.start r
    exact (abs_of_nonneg hb.1).trans_le hb.2
  · exact lt_of_le_of_lt (iSup₂_le fun _ hr =>
      le_biSup (fun r => eLpNorm (w r) 2 volume) (hsub hr)) hd.bounded
  · refine ⟨le_rfl,by norm_num,fun i => (hd.first i).mono_measure hμ,
      fun i j => (hd.second i j).mono_measure hμ,?_⟩
    have hν : strip 0 t ≤ volume := by
      rw [Measure.volume_eq_prod]
      exact Measure.prod_mono Measure.restrict_le_self le_rfl
    apply (hd.force.mono_measure hν).ae_eq
    have ha : ∀ᵐ u : ST ∂strip 0 t, u.1 ∈ Ioo 0 t :=
      Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Ioo)
    filter_upwards [ha] with z hz
    exact congrFun (indicator_of_mem (hj hz) c.force) z.2
  · intro φ hφ
    exact hd.equation φ ⟨hφ.1,hφ.2.1,hφ.2.2.trans (prod_mono_left hj)⟩

end Finn.PlaneForce
