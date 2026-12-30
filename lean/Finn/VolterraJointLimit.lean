-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraJointContinuity

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraJoint

open EnergyTest

/-! Close the zero-trace graph separately at almost every time. For the
space-time estimate use Fatou in time after strong convergence in space.
This avoids squaring and integrating the singular lag bound at zero. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a r k : ℝ} {h : Speed} {f : Field} {v : Flow} {G : Stress}
  {q : ℕ → Field} {U : ℕ → Flow} {D : ℕ → Stress}

private theorem error_limit {E : Type} [NormedAddCommGroup E] {u : Plane → E}
    {w z : ℕ → Plane → E} {δ : ℕ → ℝ≥0∞} (hδ : Tendsto δ atTop (𝓝 0))
    (hb : ∀ n, eLpNorm (w n - z n) 2 (dx Ω) < δ n)
    (hz : Tendsto (fun n => eLpNorm (z n - u) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (w n - u) 2 (dx Ω)) atTop (𝓝 0) := by
  have ht := hδ.add hz
  rw [zero_add] at ht
  refine tendsto_const_nhds.squeeze ht (fun _ => bot_le) fun n => ?_
  rw [← sub_add_sub_cancel (w n) (z n) u]
  exact (eLpNorm_add_le (by norm_num)).trans (add_le_add (hb n).le le_rfl)

theorem trace_limit {H : ℕ → Force} {B : Force}
    (ht : ∀ n, ZeroTrace Ω (q n) (H n)) (hf : MemLp f 2 (dx Ω)) (hB : MemLp B 2 (dx Ω))
    (hv : Tendsto (fun n => eLpNorm (q n - f) 2 (dx Ω)) atTop (𝓝 0))
    (hg : Tendsto (fun n => eLpNorm (H n - B) 2 (dx Ω)) atTop (𝓝 0)) :
    ZeroTrace Ω f B := by
  let δ := fun n : ℕ => ENNReal.ofReal (1 / (n + 1))
  have hδ : Tendsto δ atTop (𝓝 0) := by
    simpa [δ] using ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
  have hex (n : ℕ) : ∃ w, SmoothTest Ω w ∧ eLpNorm (w - q n) 2 (dx Ω) < δ n ∧
      eLpNorm (grad w - H n) 2 (dx Ω) < δ n := by
    obtain ⟨_,_,p,hp,h₁,h₂⟩ := ht n
    have hpos : 0 < δ n := by unfold δ; positivity
    obtain ⟨m,hm₁,hm₂⟩ := ((h₁.eventually (gt_mem_nhds hpos)).and
      (h₂.eventually (gt_mem_nhds hpos))).exists
    exact ⟨p m,hp m,hm₁,hm₂⟩
  choose w hw hv' hg' using hex
  exact ⟨hf,hB,w,hw,error_limit hδ hv' hv,error_limit hδ hg' hg⟩

private theorem square_limit {E : Type} [NormedAddCommGroup E]
    {z : ℕ → Plane → E} {w : Plane → E}
    (hz : ∀ n, MemLp (z n) 2 (dx Ω)) (hw : MemLp w 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (z n - w) 2 (dx Ω)) atTop (𝓝 0)) :
    Tendsto (fun n => eLpNorm (z n) 2 (dx Ω) ^ 2) atTop (𝓝 (eLpNorm w 2 (dx Ω) ^ 2)) := by
  have ht := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' z hz w hw).mpr hl
  apply ENNReal.Tendsto.pow
  simpa only [Lp.eNorm_toLp] using ht.eNorm

theorem mass_limit (hq : ∀ n, MemLp (q n) 2 (dx Ω)) (hf : MemLp f 2 (dx Ω))
    (hl : Tendsto (fun n => eLpNorm (q n - f) 2 (dx Ω)) atTop (𝓝 0))
    (hm : ∀ n, Measurable (Function.uncurry (D n)))
    (hD : ∀ n, ∀ s > 0, MemLp (D n s) 2 (dx Ω))
    (hG : ∀ s > 0, MemLp (G s) 2 (dx Ω))
    (hg : ∀ s > 0, Tendsto (fun n => eLpNorm (D n s - G s) 2 (dx Ω)) atTop (𝓝 0))
    (hb : ∀ n, (∫⁻ s in Ioo 0 k, LiftMild.mass (dx Ω) (D n s)) ≤
      eLpNorm (q n) 2 (dx Ω) ^ 2) :
    (∫⁻ s in Ioo 0 k, LiftMild.mass (dx Ω) (G s)) ≤ eLpNorm f 2 (dx Ω) ^ 2 := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  let F (n : ℕ) (s : ℝ) := LiftMild.mass (dx Ω) (D n s)
  have hmeas (n : ℕ) : Measurable (F n) :=
    ((hm n).eNorm.pow_const (2 : ℕ)).lintegral_prod_right'
  have he : (fun s => LiftMild.mass (dx Ω) (G s)) =ᵐ[volume.restrict (Ioo 0 k)]
      fun s => liminf (fun n => F n s) atTop := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have ht := square_limit (fun n => hD n s hs.1) (hG s hs.1) (hg s hs.1)
    simp_rw [fun n => LiftMild.sq_norm (hD n s hs.1).aestronglyMeasurable,
      LiftMild.sq_norm (hG s hs.1).aestronglyMeasurable] at ht
    exact ht.liminf_eq.symm
  rw [lintegral_congr_ae he]
  refine (lintegral_liminf_le hmeas).trans ?_
  exact (liminf_le_liminf (Eventually.of_forall hb)).trans_eq (square_limit hq hf hl).liminf_eq

/-- Arbitrary solenoidal L² data, with an energy estimate for the gradient
of the same joint version. No time-null set is removed from the velocity
identifications or from weak continuity. -/
theorem energy (A : Operators K T P) (ht : Testing K) (hz : ReverseFlow.ZeroSolver K)
    (hm : ReverseFlow.StokesMild K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hd : DualMild.Density (exterior K a)) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G) (hk : 0 < k) :
    let Ω := exterior K a
    Admissible Ω k v G ∧ (∫⁻ s in Ioo 0 k, LiftMild.mass (dx Ω) (G s)) ≤
      eLpNorm f 2 (dx Ω) ^ 2 := by
  intro Ω
  have : SFinite (dx Ω) := by unfold Ω dx; infer_instance
  obtain ⟨q,hq,hl⟩ := hd f hf
  have hdata (n : ℕ) := Geometry.datum_of_smoothTest (hq n).1 (hq n).2
  have hex (n : ℕ) : ∃ w H, Orbit K T a h r (q n) w H := by
    obtain ⟨V,B,_,_,he⟩ := A.orbits ha hh (hdata n)
    exact ⟨_,_,he r⟩
  choose U D hU using hex
  have he (n : ℕ) := smooth_energy A ht hz hm ha hh (hq n) (hU n) hk
  have hg (s : ℝ) (hs : 0 < s) := gradient_limit A ha hh hd hf hv hdata hU hl hs
  have hmG (s : ℝ) (hs : 0 < s) := A.gradient_mem ha hh hf hv hs
  have hb := mass_limit (fun n => (hdata n).1) hf.1 hl (fun n => (hU n).gradMeas)
    (fun n _ hs => A.gradient_mem ha hh (hdata n) (hU n) hs) hmG hg (fun n => (he n).2)
  obtain ⟨d,hd₀,herr⟩ := uniform_errors A ha hh hd hf hv hdata hU hl hk
  have hmV (s : ℝ) (hs : s ∈ Icc 0 k) := A.mem ha hh hf hv hs.1
  refine ⟨⟨hv.meas.aestronglyMeasurable,A.bound ha hh hf hv hk,?_,?_,?_,
    fun _ hg => weak_limit (fun n => (he n).1) hmV hd₀ herr hg⟩,hb⟩
  · apply LiftMild.mem_mass hv.gradMeas
    rw [LiftMild.mass_prod hv.gradMeas]
    exact hb.trans_lt (ENNReal.pow_lt_top hf.1.eLpNorm_lt_top)
  · filter_upwards [ae_restrict_mem measurableSet_Ioo,ae_all_iff.mpr fun n => (he n).1.trace]
      with s hs htr
    have hs' := Ioo_subset_Icc_self hs
    exact trace_limit htr (hmV s hs') (hmG s hs.1)
      (tendsto_const_nhds.squeeze hd₀ (fun _ => bot_le) fun n => herr n s hs') (hg s hs.1)
  · intro s hs
    rcases hs.1.eq_or_lt with h0|h0
    · subst s
      exact (DualMild.datum_congr hf hv.initial.symm).2
    exact (DualMild.datum_congr (DualMild.forward_datum A.window A.compose ha hh
      (lt_add_of_pos_left r h0) hf) (hv.velocity s h0).symm).2

end Finn.VolterraJoint
