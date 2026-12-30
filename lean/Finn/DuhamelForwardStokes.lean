-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DuhamelForwardTime
public import Finn.AnnulusBuildSpace
public import Finn.WindowInputs

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.DuhamelForward

/-! On each fixed domain the only extra Stokes data concern the velocity
at zero drift. Duality gives the initial value of a first-column impulse,
and restarting at an intermediate time gives its derivative. -/

structure StokesLaws (K : Set Plane) (T : Evolution) : Prop where
  velocity : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, MemLp f 4 (dx (exterior K a)) →
    Solenoidal (exterior K a) f →
    let Ω := exterior K a
    let V := fun t => T.forward a 0 t 0 f
    MildWeak.Equation Ω 0 0 V ∧ MildWeak.Trace Ω 0 V (pairing Ω f)
  gradient : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ f, MemLp f 4 (dx (exterior K a)) →
    Solenoidal (exterior K a) f →
    let Ω := exterior K a
    ∀ g : Field, SmoothTest Ω g → (∀ y, divV g y = 0) →
    Tendsto (fun t => pairing Ω f (Dx 0 (T.forward a 0 t 0 g))) (𝓝[>] 0)
      (𝓝 (pairing Ω f (Dx 0 g)))

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a s t : ℝ} {f g : Field}

theorem div_dx (hg : SmoothTest Ω g) (hd : ∀ y, divV g y = 0) (j : Fin 2) :
    ∀ y, divV (Dx j g) y = 0 := by
  intro y
  have hc (i : Fin 2) : ContDiff ℝ ∞ (fun x => g x i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hg.1
  have hzero : Dx 0 (fun x => g x 0) + Dx 1 (fun x => g x 1) = 0 := by
    funext x
    simpa only [divV, Fin.sum_univ_two, Vorticity.Dx_proj hg.1, Pi.add_apply, Pi.zero_apply]
      using hd x
  have he (i : Fin 2) : Dx i (Dx j g) y i = Dx j (Dx i (fun x => g x i)) y := by
    rw [Vorticity.Dx_proj (Tested.smooth_Dx hg j).1]
    simp_rw [Vorticity.Dx_proj hg.1, Vorticity.Dx_comm (hc i) i j]
  rw [divV, Fin.sum_univ_two, he, he,
    ← Pi.add_apply, ← Vorticity.Dx_add (Vorticity.smooth_Dx (hc 0) 0)
      (Vorticity.smooth_Dx (hc 1) 1), hzero]
  simp [Dx]

theorem div_lap (hg : SmoothTest Ω g) (hd : ∀ y, divV g y = 0) :
    ∀ y, divV (lap g) y = 0 := by
  intro y
  let w := fun i => Dx i (Dx i g)
  have hw i : DifferentiableAt ℝ (w i) y :=
    ((Tested.smooth_Dx (Tested.smooth_Dx hg i) i).1.differentiable (by simp)) y
  have he i : divV (w i) y = 0 := div_dx (Tested.smooth_Dx hg i) (div_dx hg hd i) i y
  have hh i : Dx i (w 0 + w 1) y = Dx i (w 0) y + Dx i (w 1) y := by
    simp [Dx, ((hw 0).hasFDerivAt.add (hw 1).hasFDerivAt).fderiv]
  rw [MildWeak.lap_sum]
  change divV (w 0 + w 1) y = 0
  simp only [divV, hh, PiLp.add_apply, Finset.sum_add_distrib]
  change divV (w 0) y + divV (w 1) y = 0
  rw [he, he, add_zero]

theorem primitive_of_stokes {V : Flow} {L : Field → ℝ}
    (hV : MildWeak.Equation Ω 0 s V) (h0 : MildWeak.Trace Ω s V L)
    (hg : SmoothTest Ω g) (hd : ∀ y, divV g y = 0) :
    Primitive s (L g) (fun t => pairing Ω (V t) g) (fun t => pairing Ω (V t) (lap g)) := by
  have hl := AnnulusBuild.test_lap hg
  refine Primitive.of_deriv ?_ (h0 _ hg hd)
    (fun t ht => (hV t ht _ hl (div_lap hg hd)).continuousAt) (h0 _ hl (div_lap hg hd))
  intro t ht
  simpa only [Pi.zero_apply, zero_mul, add_zero] using hV t ht _ hg hd

private theorem zero_speed : MeasurableSpeed 0 :=
  ⟨measurable_const, fun _ => ⟨le_rfl, zero_le_one⟩⟩

theorem test_mem (hg : SmoothTest Ω g) (p : ℝ≥0∞) : MemLp g p (dx Ω) :=
  (hg.1.continuous.memLp_of_hasCompactSupport hg.2.1).restrict _

private theorem remove_projection (hK : Body K) (op : WindowInputs K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (ht : 0 < t)
    (hg : SmoothTest (exterior K a) g) (hd : ∀ y, divV g y = 0) :
    grad (T.forward a 0 t 0 (P a g)) =ᵐ[dx (exterior K a)] grad (T.forward a 0 t 0 g) := by
  have hgood : VolterraSpace.Good (exterior K a) 2 g :=
    ⟨test_mem hg _, (Geometry.datum_of_smoothTest hg hd).2⟩
  obtain ⟨_,_,hp⟩ := (op.helmholtz hK) 2 (by norm_num)
  obtain ⟨hm,hs,_⟩ := hp a ha g hgood.1
  have hp' : VolterraSpace.Good (exterior K a) 2 (P a g) := ⟨hm,hs⟩
  apply VolterraRestart.gradient_congr (VolterraBridge.open_domain hK a)
    ((op.interior hK).free ha ht (by norm_num) le_rfl hp').continuousOn
    ((op.interior hK).free ha ht (by norm_num) le_rfl hgood).continuousOn
  exact VolterraRestart.flow_projected (op.stokes hK) (op.helmholtz hK) op.stokes_low op.low
    (op.stokes_restart a ha 2 (by norm_num) le_rfl) false (by norm_num) le_rfl ha
    zero_speed ht hgood (g := g) EventuallyEq.rfl

def impulse (T : Evolution) (a s : ℝ) (f : Field) : Flow :=
  fun t => T.divergence a 0 t s (Window.column f)

private theorem pair_congr (he : f =ᵐ[dx Ω] g) (v : Field) : pairing Ω f v = pairing Ω g v :=
  integral_congr_ae (he.mono fun x hx => congrArg (fun z => inner ℝ z (v x)) hx)

private theorem column_pair (hK : Body K) (op : WindowInputs K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hst : s < t)
    (hf : MemLp f 4 (dx (exterior K a)))
    (hg : SmoothTest (exterior K a) g) (hd : ∀ y, divV g y = 0) :
    pairing (exterior K a) (impulse T a s f t) g =
      -pairing (exterior K a) f (Dx 0 (T.forward a 0 (t-s) 0 g)) := by
  have S := op.frozen hK
  have ht := sub_pos.mpr hst
  have hf' : MemLp f (ENNReal.ofReal 4) (dx (exterior K a)) := by simpa using hf
  have hq : (2:ℝ) < 4 := by norm_num
  have he := (VolterraRestart.autonomous op.stokes_low S).columns a ha 4 hq s t hst f hf'
  have hm := S.column_mem hq ha ht hf'
  have hg' := test_mem hg (ENNReal.ofReal (Real.conjExponent 4))
  let := (Real.HolderConjugate.conjExponent (by norm_num : (1:ℝ) < 4)).ennrealOfReal
  have hi := Tested.integrable_inner hm hg'
  have h := (S.duality a ha 0 zero_speed 0 (t-s) ht 4 hq.le 4 le_rfl g hg').2
    _ (Window.column_size _ _ _ hf').1 hi
  simp only [VolterraTop.frozen] at h
  rw [impulse, pair_congr he, h]
  congr 1
  apply integral_congr_ae
  filter_upwards [remove_projection hK op ha ht hg hd] with x hx
  rw [hx]
  simp [Window.column, pair, Fin.sum_univ_two, grad]

theorem elapsed_time (s : ℝ) : Tendsto (fun t => t-s) (𝓝[>] s) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
  · simpa using ((tendsto_id.mono_left nhdsWithin_le_nhds :
      Tendsto id (𝓝[>] s) (𝓝 s)).sub_const s)
  · filter_upwards [self_mem_nhdsWithin] with t ht using sub_pos.mpr ht

theorem impulse_trace (hK : Body K) (op : WindowInputs K T P) (hS : StokesLaws K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hf : MemLp f 4 (dx (exterior K a)))
    (hs : Solenoidal (exterior K a) f) (s : ℝ) :
    MildWeak.Trace (exterior K a) s (impulse T a s f)
      (fun g => -pairing (exterior K a) f (Dx 0 g)) := by
  intro g hg hd
  refine ((hS.gradient a ha f hf hs g hg hd).comp (elapsed_time s)).neg.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t hst
  exact (column_pair hK op ha hst hf hg hd).symm

/-- Restart a column before the differentiation point. All data in the
resulting velocity equation belong to the solenoidal L⁴ space. -/
theorem impulse_equation (hK : Body K) (op : WindowInputs K T P) (hS : StokesLaws K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hf : MemLp f 4 (dx (exterior K a))) (s : ℝ) :
    MildWeak.Equation (exterior K a) 0 s (impulse T a s f) := by
  intro t ht g hg hd
  obtain ⟨m,hsm,hmt⟩ := exists_between ht
  let Ω := exterior K a
  let w := impulse T a s f m
  have S := op.frozen hK
  have hq : (2:ℝ) < 4 := by norm_num
  have hf' : MemLp f (ENNReal.ofReal 4) (dx Ω) := by simpa using hf
  have hw : MemLp w (ENNReal.ofReal 4) (dx Ω) := S.column_mem hq ha hsm hf'
  obtain ⟨_,hsol,hprop⟩ := S.composition.2 4 hq.le a ha 0 zero_speed s m hsm
    (Window.column f) (Window.column_size _ _ _ hf').1
  have hgood : VolterraTop.Good Ω 4 w := ⟨hw,hsol⟩
  have he (u : ℝ) (hu : m < u) : impulse T a s f u =ᵐ[dx Ω] T.forward a 0 (u-m) 0 w :=
    (hprop u hu).trans ((VolterraRestart.autonomous op.stokes_low S).forward
      a ha 4 hq m u hu w hgood)
  have h := (hS.velocity a ha w (by simpa using hw) hsol).1
    (t-m) (sub_pos.mpr hmt) _ hg hd
  have h' := h.comp t ((hasDerivAt_id' t).sub_const m)
  rw [pair_congr (he t hmt), pair_congr (he t hmt)]
  simp only [Pi.zero_apply, zero_mul, add_zero, mul_one] at h' ⊢
  refine h'.congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hmt] with u hu using pair_congr (he u hu) g

end Finn.DuhamelForward
