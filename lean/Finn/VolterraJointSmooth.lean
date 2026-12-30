-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraJoint
public import Finn.DualMild
public import Finn.VolterraAdjoint

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraJoint

open EnergyTest VolterraBridge

/-! For a smooth solenoidal datum, insert the given forward velocity in
one column of a Stokes stress. The high-exponent Duhamel formula identifies
the resulting Stokes solution at every lag. Its trace then identifies the
weak gradient with the gradient selected by the low-exponent series. -/

structure Operators (K : Set Plane) (T : Evolution) (P : Window.Projection) : Prop where
  body : Body K
  stokes : Window.Stokes K T
  helmholtz : Window.Helmholtz K P
  compose : Window.Composition K T
  dual : Window.Duality K T P
  project : Tested.ProjectionLaws K T P
  low : LowStokes K T P
  interior : Interior K T
  rep : LowRep K T P
  formulas : Window.Formulas K T P

/-- One starting time of the joint version. -/
structure Orbit (K : Set Plane) (T : Evolution) (a : ℝ) (h : Speed) (r : ℝ)
    (f : Field) (v : Flow) (G : Stress) : Prop where
  meas : Measurable (Function.uncurry v)
  gradMeas : Measurable (Function.uncurry G)
  initial : v 0 =ᵐ[dx (exterior K a)] f
  velocity : ∀ x > 0, v x =ᵐ[dx (exterior K a)] T.forward a h (x+r) r f
  gradient : ∀ x > 0, G x =ᵐ[dx (exterior K a)] grad (T.forward a h (x+r) r f)

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection}
  {a r x k : ℝ} {h : Speed} {f g : Field} {v u : Flow} {G H : Stress}

namespace Operators

variable (A : Operators K T P)
include A

theorem weighted : Window.WeightedGradient K T :=
  VolterraBridge.weighted A.body A.stokes A.helmholtz A.low A.interior A.rep

theorem window : Window K T :=
  Window.window_of_stokes A.stokes A.helmholtz A.compose A.dual A.weighted A.formulas

theorem orbits (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) :
    ∃ (V : ℝ → Flow) (D : ℝ → Stress),
      Measurable (Function.uncurry (LiftMild.row V)) ∧
      (∀ i, Measurable (Function.uncurry (LiftMild.row (LiftMild.column D i)))) ∧
      ∀ r, Orbit K T a h r f (V r) (D r) := by
  obtain ⟨V,D,hm,hd,he⟩ := forward A.body A.stokes A.helmholtz A.low A.interior A.rep ha hh hf
  refine ⟨V,D,hm,hd,fun s => ⟨hm.of_uncurry_left,?_,(he s).1,
    fun t ht => ((he s).2 t ht).1,fun t ht => ((he s).2 t ht).2⟩⟩
  exact Measurable.of_eval fun i => (hd i).of_uncurry_left

theorem smooth (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) (r : ℝ) (hx : 0 < x) :
    ContDiffOn ℝ 1 (T.forward a h (x+r) r f) (exterior K a) :=
  A.interior false a ha h hh r (x+r) (lt_add_of_pos_left r hx) 2 (by norm_num) le_rfl f
    (by simpa only [VolterraSpace.Good, Datum, ENNReal.ofReal_ofNat] using hf)

/-- A bound uniform in the observation time, including lag zero. -/
theorem uniform (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (r : ℝ) (hk : 0 < k) :
    ∃ C : ℝ≥0∞, C < ⊤ ∧ 1 ≤ C ∧ ∀ f, Datum (exterior K a) f → ∀ t ∈ Ioc 0 k,
      eLpNorm (T.forward a h (t+r) r f) 2 (dx (exterior K a)) ≤
        C * eLpNorm f 2 (dx (exterior K a)) := by
  obtain ⟨C,_,hb⟩ := A.window k hk 2 (by norm_num) 2 (by norm_num)
  refine ⟨max 1 (ENNReal.ofReal C),max_lt (by norm_num) ENNReal.ofReal_lt_top,
    le_max_left _ _,fun w hw t ht => ?_⟩
  have h' := (hb a ha h hh r (t+r) (by rwa [add_sub_cancel_right])).1 w
  rw [ENNReal.ofReal_ofNat] at h'
  have h'' := (h' hw.1 hw.2).1
  simp [decay,one_div] at h''
  exact h''.trans (mul_le_mul_left (le_max_right _ _) _)

theorem bound (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G) (hk : 0 < k) :
    (⨆ s ∈ Icc 0 k, eLpNorm (v s) 2 (dx (exterior K a))) < ⊤ := by
  obtain ⟨C,hC,h1,hb⟩ := A.uniform ha hh r hk
  refine lt_of_le_of_lt (iSup₂_le fun s hs => ?_) (ENNReal.mul_lt_top hC hf.1.eLpNorm_lt_top)
  rcases hs.1.eq_or_lt with h0|h0
  · subst s
    rw [eLpNorm_congr_ae hv.initial]
    exact le_mul_of_one_le_left bot_le h1
  rw [eLpNorm_congr_ae (hv.velocity s h0)]
  exact hb _ hf s ⟨h0,hs.2⟩

theorem mem (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G) (hx : 0 ≤ x) :
    MemLp (v x) 2 (dx (exterior K a)) := by
  rcases hx.eq_or_lt with h0|h0
  · subst x
    exact hf.1.ae_eq hv.initial.symm
  exact ((Tested.velocity_mem A.window (by norm_num) (by finiteness) ha hh
    (lt_add_of_pos_left r h0) hf.1 hf.2).1).ae_eq (hv.velocity x h0).symm

end Operators

/-- On the lag clock the sign is negative for forward evolution. -/
def load (h : Speed) (r : ℝ) (v : Flow) : Stress :=
  fun s => (-h (r+s)) • Window.column (v s)

private theorem load_mem (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G)
    (hk : 0 < k) : MemLp (Function.uncurry (load h r v)) 2 (cylinder (exterior K a) k) := by
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  have hmem : MemLp (Function.uncurry v) 2 (cylinder Ω k) := by
    apply LiftMild.mem_mass hv.meas
    rw [LiftMild.mass_prod hv.meas]
    have hb := A.bound ha hh hf hv hk
    refine lt_of_le_of_lt (b := ∫⁻ _ in Ioo (0:ℝ) k,
      (⨆ t ∈ Icc 0 k, eLpNorm (v t) 2 (dx Ω)) ^ 2) (lintegral_mono_ae ?_) ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
      rw [← LiftMild.sq_norm (hv.meas.of_uncurry_left.aestronglyMeasurable)]
      exact pow_le_pow_left₀ bot_le (le_biSup (fun t => eLpNorm (v t) 2 (dx Ω))
        (Ioo_subset_Icc_self hs)) 2
    · rw [setLIntegral_const]
      exact ENNReal.mul_lt_top (ENNReal.pow_lt_top hb) (by simp [Real.volume_Ioo])
  let d : Speed := fun t => h (r-t)
  have hd : MeasurableSpeed d := ⟨hh.1.comp (measurable_const.sub measurable_id), fun t => hh.2 _⟩
  have he : load h r v = -ReverseFlow.load d 0 v := by
    funext s
    simp [load,ReverseFlow.load,d,sub_eq_add_neg]
  rw [he]
  exact (ReverseFlow.load_mem hd 0 hmem).neg

private theorem stress_pair (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    {s : ℝ} (hs : s < x) {F D : Force} (c : ℝ) (hf : MemLp F 2 (dx (exterior K a)))
    (he : D =ᵐ[dx (exterior K a)] c • F) (hg : MemLp g 2 (dx (exterior K a))) :
    pairing (exterior K a) (T.divergence a 0 x s D) g =
      c * pairing (exterior K a) (T.divergence a 0 x s F) g := by
  rw [← ReverseFlow.divergence_smul A.window A.dual ha hs hf hg]
  have hd := (A.dual a ha 0 AnnulusBuild.zero_speed s x hs 2 le_rfl 2 le_rfl g
    (by norm_num [Real.conjExponent]; exact hg)).2
  rw [ENNReal.ofReal_ofNat] at hd
  have hw {J : Force} (hJ : MemLp J 2 (dx (exterior K a))) :=
    inner_integrable (Tested.divergence_mem A.window ha AnnulusBuild.zero_speed hs hJ) hg
  have hF := hf.const_smul c
  have hD := hF.ae_eq he.symm
  rw [hd D hD (hw hD),hd _ hF (hw hF)]
  congr 1
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy]

private theorem reflect (w : ℝ → ℝ) (hx : 0 < x) :
    (∫ s in Ioo 0 x, w s) = ∫ s in Ioo 0 x, w (x-s) := by
  rw [← integral_Ioc_eq_integral_Ioo, ← integral_Ioc_eq_integral_Ioo,
    ← intervalIntegral.integral_of_le hx.le, ← intervalIntegral.integral_of_le hx.le,
    intervalIntegral.integral_comp_sub_left w, sub_self, sub_zero]

/-- The smooth input belongs to L⁴, so the divergence branch of the
window formula applies directly. All the stress pairings use L². -/
private theorem formula (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hf : DualMild.Probe (exterior K a) f)
    (hv : Orbit K T a h r f v G) (hx : 0 < x) (hg : SmoothTest (exterior K a) g) :
    let Ω := exterior K a
    pairing Ω (v x) g = pairing Ω (T.forward a 0 x 0 f) g +
      ∫ s in Ioo 0 x, pairing Ω (T.divergence a 0 x s (load h r v s)) g := by
  let Ω := exterior K a
  have hd := Geometry.datum_of_smoothTest hf.1 hf.2
  have h4 : MemLp f 4 (dx Ω) :=
    (hf.1.1.continuous.memLp_of_hasCompactSupport (μ := volume) hf.1.2.1).restrict _
  have hg1 : MemLp g 1 (dx Ω) :=
    (hg.1.continuous.memLp_of_hasCompactSupport (μ := volume) hg.2.1).restrict _
  have h2 (s : ℝ) (hs : 0 < s) : MemLp (T.forward a h (r+s) r f) 2 (dx Ω) :=
    (Tested.velocity_mem A.window (by norm_num) (by finiteness) ha hh
      (lt_add_of_pos_right r hs) hd.1 hd.2).1
  have H := (A.formulas false a ha h hh r x hx 4 (by norm_num) f
    ⟨by simpa using h4,hd.2⟩).2 (by norm_num)
  have ht := (H g hg1 (inner_integrable (h2 x hx) (DualMild.smooth_mem hg))).2
  simp only [Window.flow, Window.signedSpeed, Bool.false_eq_true, ↓reduceIte] at ht
  dsimp only
  rw [congr_left (hv.velocity x hx),add_comm x r,ht]
  congr 1
  symm
  rw [reflect _ hx]
  refine setIntegral_congr_fun measurableSet_Ioo fun s hs => ?_
  have hs' := sub_pos.mpr hs.2
  rw [show r+x-s = r+(x-s) by ring]
  refine stress_pair A ha (sub_lt_self x hs.1) _
    (Window.column_size _ _ _ (h2 _ hs')).1 ?_ (DualMild.smooth_mem hg)
  have he := hv.velocity _ hs'
  rw [add_comm (x-s) r] at he
  filter_upwards [he] with y hy
  simp only [load,Pi.smul_apply,Window.column,hy]

private theorem same (A : Operators K T P) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : DualMild.Probe (exterior K a) f) (hv : Orbit K T a h r f v G)
    (hu : u 0 = f) (hx : 0 < x) (had : ∃ H, Admissible (exterior K a) x u H)
    (he : Forced (exterior K a) x 0 u 0 (load h r v)) :
    u x =ᵐ[dx (exterior K a)] v x := by
  have : IsLocallyFiniteMeasure (dx (exterior K a)) := by unfold dx; infer_instance
  have hd := Geometry.datum_of_smoothTest hf.1 hf.2
  have hu' := had.choose_spec.mem (right_mem_Icc.mpr hx.le)
  apply Holder.ae_of_tests (open_domain A.body a) (hu'.locallyIntegrable (by norm_num))
    ((A.mem ha hh hd hv hx.le).locallyIntegrable (by norm_num))
  intro g hg
  have ht := (hm a ha x hx u _ had (load_mem A ha hh hd hv hx) he g hg).2
  rw [hu] at ht
  exact ht.trans (formula A ha hh hf hv hx hg).symm

private theorem gradient_ae (A : Operators K T P) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hf : Datum (exterior K a) f) (hv : Orbit K T a h r f v G)
    (hx : 0 < x) (ht : ZeroTrace (exterior K a) (v x) (H x)) :
    G x =ᵐ[dx (exterior K a)] H x := by
  have : IsFiniteMeasureOnCompacts (dx (exterior K a)) := by unfold dx; infer_instance
  refine (hv.gradient x hx).trans ?_
  have hc (i : Fin 2) : Dx i (T.forward a h (x+r) r f) =ᵐ[dx (exterior K a)]
      fun y => H x y i := by
    refine VolterraBridge.identify (open_domain A.body a) (A.smooth ha hh hf r hx)
      ((ht.2.1.eval i).locallyIntegrable (by norm_num)) i fun g hg => ?_
    rw [DualMild.parts ht hg i,congr_left (hv.velocity x hx)]
  filter_upwards [ae_all_iff.mpr hc] with y hy
  exact funext hy

private theorem trace_change {D E : Force} (ht : ZeroTrace Ω f D)
    (he : E =ᵐ[dx Ω] D) : ZeroTrace Ω f E := by
  obtain ⟨hf,hD,q,hq,hv,hg⟩ := ht
  refine ⟨hf,hD.ae_eq he.symm,q,hq,hv,hg.congr fun n => ?_⟩
  exact eLpNorm_congr_ae ((EventuallyEq.rfl (f := grad (q n))).sub he.symm)

/-- The data norm bounds the space-time L² norm of the gradient. This
uses the variational energy identity after moving the one-column load
back to the left side. -/
theorem smooth_energy (A : Operators K T P) (ht : Testing K)
    (hz : ReverseFlow.ZeroSolver K) (hm : ReverseFlow.StokesMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hh : MeasurableSpeed h)
    (hf : DualMild.Probe (exterior K a) f) (hv : Orbit K T a h r f v G)
    (hk : 0 < k) :
    let Ω := exterior K a
    Admissible Ω k v G ∧ (∫⁻ s in Ioo 0 k, LiftMild.mass (dx Ω) (G s)) ≤
      eLpNorm f 2 (dx Ω) ^ 2 := by
  intro Ω
  have : SFinite (dx Ω) := by unfold Ω dx; infer_instance
  have hd := Geometry.datum_of_smoothTest hf.1 hf.2
  obtain ⟨u,h0,hu⟩ := ReverseFlow.stokes_solution hz ha hf.1 hf.2
    (fun t ht => load_mem A ha hh hd hv ht)
  have he (s : ℝ) (hs : 0 ≤ s) : u s =ᵐ[dx Ω] v s := by
    rcases hs.eq_or_lt with he|he
    · subst s
      rw [h0]
      exact hv.initial.symm
    exact same A hm ha hh hf hv h0 he (hu s he).1 (hu s he).2
  obtain ⟨⟨H,hH⟩,heq⟩ := hu k hk
  have hw := ReverseFlow.admissible_congr hH hv.meas.aestronglyMeasurable
    (fun s hs => he s hs.1)
  let d : Speed := fun s => -h (r-s)
  have hload : load h r v = ReverseFlow.load d 0 v := by
    funext s
    simp [load,ReverseFlow.load,d]
  rw [hload] at heq
  have hprod := ReverseFlow.product_eq hH.meas hv.meas.aestronglyMeasurable
    (fun s hs => he s hs.1.le)
  have hforce := forced_of_momentum (ReverseFlow.momentum heq hprod)
  have hs : MeasurableSpeed (reversed d 0) := by
    have eq : reversed d 0 = fun s => h (r+s) := by funext s; simp [reversed,d]
    rw [eq]
    exact ⟨hh.1.comp (measurable_const.add measurable_id),fun _ => hh.2 _⟩
  have hb := LiftMild.tested_orbit ht ha hs hk hw hforce
  have hgrad : ∀ᵐ s ∂volume.restrict (Ioo 0 k), G s =ᵐ[dx Ω] H s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo,hw.trace] with s hs' htr
    exact gradient_ae A ha hh hd hv hs'.1 htr
  have hmass : (∫⁻ s in Ioo 0 k, LiftMild.mass (dx Ω) (G s)) ≤
      eLpNorm f 2 (dx Ω) ^ 2 := by
    rw [kinetic,kinetic,eLpNorm_congr_ae hv.initial] at hb
    refine le_trans (lintegral_mono_ae ?_) ((le_add_left le_rfl).trans hb)
    filter_upwards [hgrad] with s hs'
    refine lintegral_mono_ae ?_
    filter_upwards [hs'] with y hy
    rw [hy, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
      (Extension.norm_le_matrixSize _) _)
  refine ⟨⟨hw.meas,hw.bounded,?_,?_,hw.sol,hw.weak⟩,hmass⟩
  · apply LiftMild.mem_mass hv.gradMeas
    rw [LiftMild.mass_prod hv.gradMeas]
    exact hmass.trans_lt (ENNReal.pow_lt_top hd.1.eLpNorm_lt_top)
  · filter_upwards [hw.trace,hgrad] with s htr hs'
    exact trace_change htr hs'

end Finn.VolterraJoint
