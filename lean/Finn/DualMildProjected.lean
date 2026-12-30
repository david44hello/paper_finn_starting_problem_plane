-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.DualMildLinear
public import Finn.LiftMildEnergy
public import Finn.ReverseFlow

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.DualMild

open EnergyTest

open AnnulusBuild (zero_speed)

/-! Identify the zero-speed adjoint using only the projected forward
solution for one smooth solenoidal datum. In particular the weak trace
on compact solenoidal tests fixes the whole initial L² class. -/

variable {K Ω : Set Plane} {T : Evolution} {P : Window.Projection} {a s t k : ℝ}
  {v : Flow} {G : Stress} {f g : Field}

private theorem eq_of_pairing (hf : MemLp f 2 (dx Ω)) (hg : MemLp g 2 (dx Ω))
    (he : pairing Ω f (f-g) = pairing Ω g (f-g)) : f =ᵐ[dx Ω] g := by
  have hm := hf.sub hg
  have hz : pairing Ω (f-g) (f-g) = 0 := by
    have hsub : pairing Ω (f-g) (f-g) = pairing Ω f (f-g) - pairing Ω g (f-g) := by
      unfold pairing
      rw [← integral_sub (inner_integrable hf hm) (inner_integrable hg hm)]
      simp only [Pi.sub_apply, inner_sub_left]
    rw [hsub, he, sub_self]
  have h0 : inner ℝ (hm.toLp (f-g)) (hm.toLp (f-g)) = 0 := by
    rw [L2.inner_def, ← hz]
    apply integral_congr_ae
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [hy]
  have ha := hm.coeFn_toLp.symm.trans (Lp.eq_zero_iff_ae_eq_zero.mp (inner_self_eq_zero.mp h0))
  filter_upwards [ha] with y hy
  exact sub_eq_zero.mp hy

theorem eq_of_probes (hd : Density Ω) (hf : Datum Ω f) (hg : Datum Ω g)
    (he : ∀ q, Probe Ω q → pairing Ω f q = pairing Ω g q) : f =ᵐ[dx Ω] g := by
  obtain ⟨_,q,_,hq,_,hl⟩ := approximate hd (hf.1.sub hg.1)
  exact eq_of_pairing hf.1 hg.1
    (tendsto_nhds_unique ((hl f hf).congr fun n => he _ (hq n)) (hl g hg))

/-- For a solenoidal input the projected and forward responses agree
in L². This needs no pointwise normalization of the projection. -/
theorem projected_forward (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hden : Density (exterior K a)) {h : Speed}
    (hh : MeasurableSpeed h) (hst : s < t) (hf : Datum (exterior K a) f) :
    T.projected a h t s f =ᵐ[dx (exterior K a)] T.forward a h t s f := by
  obtain ⟨_,_,hQ⟩ := hq 2 (by norm_num)
  rw [ENNReal.ofReal_ofNat] at hQ
  obtain ⟨hm,hsol,_⟩ := hQ a ha f hf.1
  have h₁ := datum_congr (forward_datum hw hc ha hh hst ⟨hm,hsol⟩)
    ((hp a ha h hh s t hst).2 f hf.1).symm
  refine eq_of_probes hden h₁ (forward_datum hw hc ha hh hst hf) fun q hq' => ?_
  rw [initial_pair hw hd hp ha hh hst hq' hf, orbit, sub_sub_cancel]
  exact ((Tested.duality_of_window hw hq hd hp).projected a ha h hh s t hst
    q hq'.1 hq'.2 f hf.1).2

private theorem orbit_zero (hw : Window K T) (hF : Window.Formulas K T P)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hk : 0 < k) (t : ℝ) (hg : Datum (exterior K a) g) :
    orbit T a 0 t g k =ᵐ[dx (exterior K a)] T.forward a 0 k 0 g := by
  have h₁ := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha zero_speed
    (sub_lt_self t hk) hg.1 hg.2).2
  have h₂ := (Tested.velocity_mem hw (by norm_num) (by finiteness) ha zero_speed hk hg.1 hg.2).1
  have h := (hF true a ha 0 zero_speed (-t) k hk 2 (by norm_num) g
    ⟨by simpa using hg.1,hg.2⟩).1 2 le_rfl le_rfl false 0
  simp only [Window.Tested, Window.component, Window.flow, Window.signedSpeed,
    Bool.false_eq_true, ↓reduceIte, neg_neg, show -(-t+k) = t-k by ring,
    Pi.zero_apply, zero_mul, integral_zero, add_zero] at h
  exact eq_of_pairing h₁ h₂ (h _ (by norm_num [Real.conjExponent]; exact h₁.sub h₂)
    (inner_integrable h₁ (h₁.sub h₂))).2

/-- Only a single projected homogeneous Stokes solution, with no
prescribed time-zero value or equation, is required here. -/
def StokesRegular (K : Set Plane) (T : Evolution) : Prop :=
  ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ g, Probe (exterior K a) g → ∀ k > 0,
    ∃ (v : Flow) (G : Stress), Admissible (exterior K a) k v G ∧
      ∀ r > 0, v r =ᵐ[dx (exterior K a)] T.projected a 0 r 0 g

theorem stokesRegular (hreg : LiftMild.ProjectedRegular K T) : StokesRegular K T := by
  intro a ha g hg k hk
  obtain ⟨V,D,_,_,horb⟩ := hreg a ha 0 continuous_const zero_speed g (smooth_mem hg.1)
  exact ⟨V 0,D 0,(horb 0).1 k hk, fun r hr => by simpa using (horb 0).2.2 r hr⟩

private theorem projected_initial (hl : MildWeak.SpatialLaws K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hden : Density (exterior K a)) (hk : 0 < k)
    (hg : Datum (exterior K a) g) (hv : Admissible (exterior K a) k v G)
    (he : ∀ r > 0, v r =ᵐ[dx (exterior K a)] T.projected a 0 r 0 g) :
    v 0 =ᵐ[dx (exterior K a)] g := by
  have h0 := left_mem_Icc.mpr hk.le
  refine eq_of_probes hden ⟨hv.mem h0,hv.sol 0 h0⟩ hg fun q hq => ?_
  have ht := hl.projected a ha 0 continuous_const zero_speed 0 g hg.1 q hq.1 hq.2
  have hh : Icc 0 k ∈ 𝓝[>] (0:ℝ) := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hk)] with r hr hr'
    exact ⟨le_of_lt hr, le_of_lt hr'⟩
  refine tendsto_nhds_unique
    ((hv.weak q (smooth_mem hq.1) 0 h0).mono_of_mem_nhdsWithin hh).tendsto (ht.congr' ?_)
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact pairing_congr (he r hr).symm EventuallyEq.rfl

theorem orbitEquation_zero (hw : Window K T) (hc : Window.Composition K T)
    (hq : Window.Helmholtz K P) (hd : Window.Duality K T P) (hp : Tested.ProjectionLaws K T P)
    (hF : Window.Formulas K T P) (hi : Adjoint.Diagonal K T)
    (hl : MildWeak.SpatialLaws K T) (hreg : StokesRegular K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hden : Density (exterior K a)) (hk : 0 < k)
    (hj : ∀ g, Probe (exterior K a) g → AEStronglyMeasurable
      (Function.uncurry (orbit T a 0 t g)) (cylinder (exterior K a) k)) :
    OrbitEquation K T a 0 t k := by
  intro g hg
  obtain ⟨v,G,hv,he⟩ := hreg a ha g hg k hk
  have hdata := Geometry.datum_of_smoothTest hg.1 hg.2
  have hs (r : ℝ) (hr : 0 ≤ r) : v r =ᵐ[dx (exterior K a)] orbit T a 0 t g r := by
    rcases hr.eq_or_lt with hr|hr
    · subst r
      exact (projected_initial hl ha hden hk hdata hv he).trans
        (terminal_eq hi ha zero_speed hg t).symm
    exact (he r hr).trans ((projected_forward hw hc hq hd hp ha hden zero_speed hr hdata).trans
      (orbit_zero hw hF ha hr t hdata).symm)
  have hm := hj g hg
  refine ⟨⟨G,ReverseFlow.admissible_congr hv hm (fun r hr => hs r hr.1)⟩, ?_⟩
  have hlaw := hl.laws hw hq (fun a ha h hh x y hxy => (hp a ha h hh x y hxy).2) hc
  have hv' := LiftMild.projected_forced (r := 0) hlaw ha continuous_const zero_speed
    hdata.1 hk hv (fun x hx => by simpa only [add_zero] using! he x hx)
  have hprod := ReverseFlow.product_eq hv.meas hm (fun r hr => hs r hr.1.le)
  refine ReverseFlow.momentum ?_ hprod
  have hload : ReverseFlow.load 0 t (orbit T a 0 t g) = 0 := by
    funext r
    simp [ReverseFlow.load]
  rw [hload]
  exact hv'

end Finn.DualMild
