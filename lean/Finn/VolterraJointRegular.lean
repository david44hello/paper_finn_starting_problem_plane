-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraJointLimit
public import Finn.VolterraTop

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraJoint

open EnergyTest

/-! Project in the L² Hilbert space onto the closure of compact solenoidal
tests. This choice gives the sharp initial bound, and duality identifies
its orbit with the specified projected evolution at every positive lag. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a s t : ℝ} {h : Speed} {e f g : Field}

theorem projection (hd : DualMild.Density Ω) (he : MemLp e 2 (dx Ω)) :
    ∃ f, Datum Ω f ∧ eLpNorm f 2 (dx Ω) ≤ eLpNorm e 2 (dx Ω) ∧
      ∀ g, Datum Ω g → pairing Ω f g = pairing Ω e g := by
  obtain ⟨w,q,hb,hq,hl,hpair⟩ := DualMild.approximate hd he
  have hw := (memLp_iff_eLpNorm_of_ne_zero two_ne_zero).mpr (hb.trans_lt he.eLpNorm_lt_top)
  have hm (n : ℕ) := DualMild.smooth_mem (hq n).1
  refine ⟨w,⟨hw,?_⟩,hb,fun u hu => ?_⟩
  · intro φ hφ
    let b : Field := fun y => WithLp.toLp 2 fun i => Dx i φ y
    have hb' : MemLp b 2 (dx Ω) := by
      refine memLp_piLp_iff.mpr fun i => ?_
      have hc : Continuous (Dx i φ) :=
        (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
      exact (hc.memLp_of_hasCompactSupport (μ := volume)
        (hφ.2.1.fderiv_apply ℝ (axis i))).restrict _
    have eq (u : Field) : pairing Ω u b = ∫ y, ∑ i, u y i * Dx i φ y ∂dx Ω := by
      simp [b,pairing,PiLp.inner_apply,RCLike.inner_apply,mul_comm]
    rw [← eq]
    refine tendsto_nhds_unique (DualMild.pairing_limit hm hw hb' hl)
      (tendsto_const_nhds.congr fun n => ?_)
    rw [eq]
    exact ((Geometry.datum_of_smoothTest (hq n).1 (hq n).2).2 φ hφ).symm
  · rw [DualMild.pairing_comm Ω e u]
    refine tendsto_nhds_unique (DualMild.pairing_limit hm hw hu.1 hl)
      ((hpair u hu).congr fun n => DualMild.pairing_comm Ω _ _)

private theorem adjoint_datum (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hst : s < t) (hg : Datum (exterior K a) g) :
    Datum (exterior K a) (T.adjoint a h t s g) := by
  have hs := A.compose.1 true 2 (by norm_num) a ha h hh (-t) (-s) (neg_lt_neg hst) g
    (by simpa [Window.velocity,Datum] using hg)
  refine ⟨(Tested.velocity_mem A.window (by norm_num) (by finiteness) ha hh hst hg.1 hg.2).2,?_⟩
  simpa only [Window.velocity,Window.flow,ite_true,neg_neg] using hs.2.1

theorem projected_eq (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hd : DualMild.Density (exterior K a)) (hh : MeasurableSpeed h) (hst : s < t)
    (he : MemLp e 2 (dx (exterior K a))) (hf : Datum (exterior K a) f)
    (hp : ∀ g, Datum (exterior K a) g →
      pairing (exterior K a) f g = pairing (exterior K a) e g) :
    T.forward a h t s f =ᵐ[dx (exterior K a)] T.projected a h t s e := by
  obtain ⟨_,_,hP⟩ := A.helmholtz 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hP
  obtain ⟨hm,hs,_⟩ := hP a ha e he
  have hu := DualMild.forward_datum A.window A.compose ha hh hst hf
  have hv := DualMild.datum_congr
    (DualMild.forward_datum A.window A.compose ha hh hst (f := P a e) ⟨hm,hs⟩)
    ((A.project a ha h hh s t hst).2 e he).symm
  refine DualMild.eq_of_probes hd hu hv fun q hq => ?_
  have hq' := Geometry.datum_of_smoothTest hq.1 hq.2
  rw [DualMild.initial_pair A.window A.dual A.project ha hh hst hq hf,
    DualMild.orbit,sub_sub_cancel,hp _ (adjoint_datum A ha hh hst hq')]
  exact ((Tested.duality_of_window A.window A.helmholtz A.dual A.project).projected
    a ha h hh s t hst q hq.1 hq.2 e he).2.symm

/-- Joint projected regularity using only the zero-speed solver and the
tested Stokes formula as variational evolution inputs. -/
theorem projectedRegular (A : Operators K T P) (ht : Testing K)
    (hz : ReverseFlow.ZeroSolver K) (hm : ReverseFlow.StokesMild K T)
    (hd : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a)) :
    LiftMild.ProjectedRegular K T := by
  intro a ha h _ hh e he
  obtain ⟨f,hf,hb,hp⟩ := projection (hd a ha) he
  obtain ⟨V,G,hV,hG,hv⟩ := A.orbits ha hh hf
  refine ⟨V,G,hV,hG,fun r => ⟨fun k hk =>
    (energy A ht hz hm ha (hd a ha) hh hf (hv r) hk).1,?_,fun x hx => ?_⟩⟩
  · rw [eLpNorm_congr_ae (hv r).initial]
    exact hb
  · exact ((hv r).velocity x hx).trans
      (projected_eq A ha (hd a ha) hh (lt_add_of_pos_left r hx) he hf hp)

/-- Starting with homogeneous zero-speed regularity on compact solenoidal
tests and the linear solver. The latter is used only at zero speed. -/
theorem projectedRegular_of_stokes (A : Operators K T P) (ht : Testing K)
    (hi : Adjoint.Diagonal K T) (hl : MildWeak.SpatialLaws K T)
    (hz : LiftMild.Solver K) (hreg : DualMild.StokesRegular K T)
    (hd : ∀ a ∈ Ioc (0:ℝ) (1/4), DualMild.Density (exterior K a)) :
    LiftMild.ProjectedRegular K T := by
  have hm := DualMild.stokesMild_of_regular A.body ht A.stokes A.helmholtz A.compose A.dual
    A.weighted A.formulas hi A.project
    (VolterraBridge.gradient A.body A.interior A.helmholtz A.project)
    A.interior.continuousSlices hl hreg hd
  exact projectedRegular A ht (ReverseFlow.zeroSolver hz) hm hd

/-- With both Volterra representations, derive the tested formulas from
the series and recover density from the existing existence and testing
inputs. No projected regularity for nonzero speed is an input. -/
theorem projectedRegular_of_inputs (hK : Body K)
    (hs : Window.Stokes K T) (hp : Window.Helmholtz K P) (hc : Window.Composition K T)
    (hd : Window.Duality K T P) (L : VolterraBridge.LowStokes K T P)
    (H : VolterraTop.HighStokes K T P) (hi : VolterraBridge.Interior K T)
    (hlow : VolterraBridge.LowRep K T P) (hhigh : VolterraTop.HighRep K T P)
    (hl : MildWeak.SpatialLaws K T) (h₀ : Adjoint.Diagonal K T)
    (hq : Tested.ProjectionLaws K T P) (ht : Testing K) (hz : LiftMild.Solver K)
    (hreg : DualMild.StokesRegular K T) (hx : InitialPerturb.Existence K) :
    LiftMild.ProjectedRegular K T :=
  projectedRegular_of_stokes (P := P)
    ⟨hK,hs,hp,hc,hd,hq,L,hi,hlow,VolterraTop.formulas hK hs hp L hi hlow H hhigh⟩
    ht h₀ hl hz hreg (DualMild.density_of_existence ht hx)

end Finn.VolterraJoint
