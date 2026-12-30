-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.FarSourceJoint
public import Finn.FarSourceFlux

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Finn.FarSource
open Vorticity

/-! Optional family properties of the two spatial operators. They are
separate from the estimates because arbitrary choices of representatives
on individual slices need not be jointly measurable. -/

variable {I : Set ℝ} {K Ω : Set Plane} {T : Evolution} {E : Field}
  {ζ ρ : Scalar} {h : Speed} {v : Flow} {F : Stress} {ψ : ℝ → Scalar}
  {p r S C : ℝ≥0∞}

/-- Action on measurable families of compactly supported mean-zero data. -/
def Bogovskii.Families (b : Bogovskii p) : Prop :=
  ∀ I : Set ℝ, MeasurableSet I → ∀ f, Joint I f →
    (∀ᵐ s : ℝ, s ∈ I → tsupport (f s) ⊆ annulus ∧ ZeroIntegral (f s) ∧ MemLp (f s) p volume) →
    Joint I (fun s => b.solve (f s))

/-- Action on measurable families of whole-plane solenoidal data. -/
def PlaneStreams.Families (L : PlaneStreams p r) : Prop :=
  ∀ I : Set ℝ, MeasurableSet I → ∀ u : Flow, Joint I u →
    (∀ s ∈ I, MemLp (u s) p volume ∧ Solenoidal univ (u s) ∧ MemLp (u s) r (dx annulus)) →
    Joint I (fun s => L.potential (u s))

theorem System.joint_primitive {b : Bogovskii p}
    (hs : System I ζ ρ h v F ψ (primitive b ζ ρ h v F) p r C)
    (hI : MeasurableSet I) (hd : JointData I Ω h v F) (hb : b.Families) :
    Joint I (primitive b ζ ρ h v F) := by
  refine hb I hI (b₀' ζ ρ h v F) (joint_centered (hd.zero hs.mask) hs.bump) ?_
  filter_upwards [hs.stress] with s hf
  exact fun hi => ⟨(hf hi).centered.support, (hf hi).meanZero, (hf hi).centered.mem⟩

structure JointResult (I : Set ℝ) (u : Flow) (c : Coefficients) : Prop where
  velocity : Joint I u
  error : Joint I c.error
  first : ∀ i, Joint I (c.first i)
  second : ∀ i j, Joint I (c.second i j)
  force : Joint I c.force

theorem Equations.joint {B : Flow} (he : Equations I ζ ρ h v F ψ B)
    (hd : JointData I Ω h v F) (hψ : Joint I ψ) (hB : Joint I B) :
    JointResult I (cutVelocity ζ v ψ) (coefficients ζ ρ h v F ψ B) := by
  have hz := he.mask
  have hq := hd.error hz hψ
  have hm : AEStronglyMeasurable (m ζ v ψ) (volume.restrict I) := hq.integral_prod_right'
  have hr : AEStronglyMeasurable (fun x : ST => ρ x.2) ((volume.restrict I).prod volume) :=
    (he.bump.1.1.continuous.comp continuous_snd).aestronglyMeasurable
  refine ⟨hd.cut hz hψ, joint_centered hq he.bump, ?_, ?_, hd.force hz⟩
  · intro i
    have hdri : Joint I (fun s => driftSource ρ (h s) (m ζ v ψ s) i) := by
      by_cases hi : i = 0
      · subst i
        exact (hd.speed.aestronglyMeasurable.mul hm).comp_fst.mul hr
      have hz' : (fun s => driftSource ρ (h s) (m ζ v ψ s) i) = 0 := by
        funext s y
        simp [driftSource, hi]
      rw [hz']
      exact aestronglyMeasurable_const
    have hc : Continuous (fun z : Vec => z i) := by fun_prop
    exact ((hd.first hz i).add hdri).add (hc.comp_aestronglyMeasurable hB)
  intro i j
  have hdiff : Joint I (fun s => diffusionSource ρ (m ζ v ψ s) i j) := by
    by_cases hi : i = j
    · subst j
      unfold Joint Function.uncurry
      simp only [diffusionSource, ↓reduceIte]
      exact (hm.comp_fst.mul hr).neg
    have hz' : (fun s => diffusionSource ρ (m ζ v ψ s) i j) = 0 := by
      funext s y
      simp [diffusionSource, hi]
    rw [hz']
    exact aestronglyMeasurable_const
  exact (hd.second hz i j).add hdiff

theorem PlaneStreams.Families.extend {L : PlaneStreams p r} (hl : L.Families)
    (hI : MeasurableSet I) (hΩ : MeasurableSet Ω) (ho : annulus ⊆ Ω)
    (hm : AEStronglyMeasurable (Function.uncurry v) ((volume.restrict I).prod (dx Ω)))
    (hv : ∀ s ∈ I, MemLp (v s) p (dx Ω)) (hd : ∀ s ∈ I, Solenoidal Ω (v s))
    (ha : ∀ s ∈ I, MemLp (v s) r (dx annulus)) :
    Joint I (fun s => L.potential (Ω.indicator (v s))) := by
  refine hl I hI (FarSource.extend Ω v) (joint_extend hΩ hm) ?_
  intro s hs
  refine ⟨(memLp_indicator_iff_restrict hΩ.nullMeasurableSet).mpr (hv s hs),
    solenoidal_extend hΩ (hd s hs), (ha s hs).ae_eq ?_⟩
  exact ae_restrict_of_forall_mem measurable_annulus fun y hy => (indicator_of_mem (ho hy) _).symm

theorem LinearResult.joint_fields {P : Trajectory} {L : PlaneStreams 4 6} {b : Bogovskii 3}
    (hr : LinearResult K T E P ζ ρ (linearStream L K E P) (primitive b ζ ρ P.h P.v P.F) C)
    (hK : Body K) (hE : Lift E) (hp : P.Solution K T E) (ha : ∀ t, P.annulus t < ⊤)
    (hl : L.Families) (hb : b.Families) :
    JointResult P.I (cutVelocity ζ P.v (linearStream L K E P))
      (coefficients ζ ρ P.h P.v P.F (linearStream L K E P) (primitive b ζ ρ P.h P.v P.F)) := by
  have hI := time_measurable hp.2.2.1
  have hd : JointData P.I (exterior K P.a) P.h P.v P.F :=
    ⟨Tested.measurable_exterior hK _, outside_exterior hK hp.1,
      P.h.mono'.measurable, hp.2.2.2.1, hp.2.2.2.2.1⟩
  refine hr.toEquations.joint hd ?_ (hr.joint_primitive hI hd hb)
  have hm : AEStronglyMeasurable (Function.uncurry (P.z E))
      ((volume.restrict P.I).prod (dx (exterior K P.a))) :=
    hd.velocity.add ((measurable_const.mul hd.speed).aestronglyMeasurable.comp_fst.smul
      hE.1.continuous.aestronglyMeasurable.comp_snd)
  refine hl.extend hI hd.domain (annulus_sub hK hp.1) hm
    (fun _ => Tested.z_memLp hE hp) hp.2.2.2.2.2.1 ?_
  intro s hs
  have hv : MemLp (P.v s) 6 (dx annulus) :=
    (memLp_iff_eLpNorm_of_pos (by norm_num)).mpr ((annulus_le P hs le_rfl).trans_lt (ha s))
  exact hv.add (((Tested.lift_memLp hE).restrict _).const_smul _)

theorem EnergyResult.joint_fields {P : EnergyData} {L : PlaneStreams 2 2} {b : Bogovskii 2}
    (hr : EnergyResult K P ζ ρ (energyStream L K P) (primitive b ζ ρ P.h P.z P.f) S C)
    (hK : Body K) (hp : P.Valid K) (hl : L.Families) (hb : b.Families) :
    JointResult (Ioo 0 P.T) (cutVelocity ζ P.z (energyStream L K P))
      (coefficients ζ ρ P.h P.z P.f (energyStream L K P) (primitive b ζ ρ P.h P.z P.f)) := by
  have hd : JointData (Ioo 0 P.T) (exterior K P.a) P.h P.z P.f :=
    ⟨Tested.measurable_exterior hK _, outside_exterior hK hp.1,
      hp.2.1.1.measurable, hp.2.2.2.2.2.1.1, hp.2.2.2.2.1.aestronglyMeasurable⟩
  refine hr.toEquations.joint hd ?_ (hr.joint_primitive measurableSet_Ioo hd hb)
  have ho := annulus_sub hK hp.1
  exact hl.extend measurableSet_Ioo hd.domain ho hd.velocity
    (fun _ hs => energy_velocity hp (Ioo_subset_Icc_self hs))
    (fun s hs => hp.2.2.2.2.2.2.2.1 s (Ioo_subset_Icc_self hs))
    (fun _ hs => (energy_velocity hp (Ioo_subset_Icc_self hs)).mono_measure
      (Measure.restrict_mono_set volume ho))

end Finn.FarSource
