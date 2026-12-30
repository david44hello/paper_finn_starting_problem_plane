-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.StokesEight

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.StokesEight

open VolterraSpace FixedDomain ClassicalData SpatialEmbedding
attribute [local instance] SpatialEmbedding.fact8

variable {Ω K : Set Plane} {S : FixedDomain.Semigroup} {P : Field → Field} {a t : ℝ}

private theorem on_closure {f g : Field} (ho : IsOpen Ω)
    (hf : ContinuousOn f (closure Ω)) (hg : ContinuousOn g (closure Ω))
    (he : f =ᵐ[dx Ω] g) : EqOn f g (closure Ω) := by
  have h := Measure.eqOn_open_of_ae_eq he ho (hf.mono subset_closure) (hg.mono subset_closure)
  intro y hy
  have : NeBot (𝓝[Ω] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
  have h₁ : Tendsto f (𝓝[Ω] y) (𝓝 (f y)) := (hf y hy).mono subset_closure
  have h₂ : Tendsto g (𝓝[Ω] y) (𝓝 (g y)) := (hg y hy).mono subset_closure
  refine tendsto_nhds_unique (h₁.congr' ?_) h₂
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact h hx

private theorem sup_on_closure {f : Field} (ho : IsOpen Ω)
    (hf : ContinuousOn f (closure Ω)) {M : ℝ} (hm : 0 ≤ M)
    (hb : eLpNorm f ⊤ (dx Ω) ≤ ENNReal.ofReal M) :
    ∀ y ∈ closure Ω, ‖f y‖ ≤ M := by
  have he : (fun y => min ‖f y‖ M) =ᵐ[dx Ω] (fun y => ‖f y‖) := by
    filter_upwards [eNorm_ae_le_eLpNormEssSup f (dx Ω)] with y hy
    have h := hy.trans (eLpNormEssSup_le_eLpNorm_top.trans hb)
    rw [← ofReal_norm] at h
    exact min_eq_left ((ENNReal.ofReal_le_ofReal_iff hm).mp h)
  have hmin : ContinuousOn (fun y => min ‖f y‖ M) Ω := by
    have h := hf.norm.mono (subset_closure (s := Ω))
    exact continuous_min.comp_continuousOn (h.prodMk continuousOn_const)
  have hh := Measure.eqOn_open_of_ae_eq he ho hmin (hf.norm.mono subset_closure)
  intro y hy
  have : NeBot (𝓝[Ω] y) := mem_closure_iff_nhdsWithin_neBot.mp hy
  have h₁ : Tendsto (fun x => ‖f x‖) (𝓝[Ω] y) (𝓝 ‖f y‖) := (hf.norm y hy).mono subset_closure
  refine le_of_tendsto h₁ ?_
  filter_upwards [self_mem_nhdsWithin] with x hx
  exact min_eq_left_iff.mp (hh hx)

/-- Evaluation is a bounded linear map because the Lipschitz
representative is unique up to and including the boundary. -/
private theorem evaluations (ho : IsOpen Ω) (A : L Ω →L[ℝ] L Ω) {B C : ℝ}
    (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hs : ∀ f, eLpNorm (⇑(A f)) ⊤ (dx Ω) ≤ ENNReal.ofReal (C * ‖f‖))
    (hl : ∀ f, ∃ w : Field, w =ᵐ[dx Ω] A f ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, dist (w x) (w y) ≤ B * ‖f‖ * dist x y) :
    ∃ ev : Plane → L Ω →L[ℝ] Vec, (∀ f, (fun y => ev y f) =ᵐ[dx Ω] A f) ∧
      (∀ x ∈ closure Ω, ∀ f, ‖ev x f‖ ≤ C * ‖f‖) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ f, dist (ev x f) (ev y f) ≤ B * ‖f‖ * dist x y := by
  choose w hw h using hl
  have hc (f : L Ω) : ContinuousOn (w f) (closure Ω) := by
    have hlip : LipschitzOnWith ⟨B * ‖f‖, by positivity⟩ (w f) (closure Ω) :=
      LipschitzOnWith.of_dist_le_mul (h f)
    exact hlip.continuousOn
  have hb (f : L Ω) := sup_on_closure ho (hc f) (mul_nonneg hC (norm_nonneg f))
    ((eLpNorm_congr_ae (hw f)).le.trans (hs f))
  have hex (y : Plane) : ∃ e : L Ω →L[ℝ] Vec, y ∈ closure Ω → ∀ f, e f = w f y := by
    by_cases hy : y ∈ closure Ω
    · suffices ∃ e : L Ω →L[ℝ] Vec, ∀ f, e f = w f y by
        exact ⟨this.choose,fun _ => this.choose_spec⟩
      refine clm (fun f => w f y) ?_ hC (fun f => hb f y hy)
      intro f g
      have he : w (f-g) =ᵐ[dx Ω] w f - w g := by
        refine (hw (f-g)).trans ?_
        rw [map_sub]
        exact (Lp.coeFn_sub _ _).trans ((hw f).symm.sub (hw g).symm)
      exact on_closure ho (hc _) ((hc _).sub (hc _)) he hy
    exact ⟨0,fun h => (hy h).elim⟩
  choose ev he using hex
  refine ⟨ev,?_,fun x hx f => (congrArg norm (he x hx f)).le.trans (hb f x hx),?_⟩
  · intro f
    filter_upwards [ae_restrict_mem ho.measurableSet,hw f] with y hy h'
    exact (he y (subset_closure hy) f).trans h'
  intro x hx y hy f
  rw [he x hx f,he y hy f]
  exact h f x hx y hy

variable (H : Initial K S P) (ha : a ∈ Ioc (0:ℝ) (1/4))
include H ha

private theorem lip (R : Estimates K (seed S P) a) :
    ∃ C : ℝ, 0 < C ∧ ∀ t ∈ Ioc (0:ℝ) 1, ∀ f : L (exterior K a),
      ∃ w : Field, w =ᵐ[dx (exterior K a)] action K (seed S P) a t f ∧
      ∀ x ∈ closure (exterior K a), ∀ y ∈ closure (exterior K a),
        dist (w x) (w y) ≤ C * t ^ (-(5/8:ℝ)) * ‖f‖ * dist x y := by
  obtain ⟨B,hB,h⟩ := R.spatial
  obtain ⟨D,hD,hp⟩ := project H ha
  refine ⟨B*D,mul_pos hB hD,?_⟩
  intro t ht f
  obtain ⟨hm,hs,hb⟩ := hp _ (Lp.memLp f)
  obtain ⟨w,hw,hl⟩ := h t ht _ hm hs
  refine ⟨w,hw.trans (represents H ha ht.1 f).symm,?_⟩
  have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
    (Lp.memLp f).eLpNorm_ne_top) hb
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ← Lp.norm_def] at h'
  intro x hx y hy
  refine (hl x hx y hy).trans ?_
  rw [mul_right_comm B D, mul_assoc (B * _ ) D]
  have ht' := ht.1
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h'
    (mul_nonneg hB.le (Real.rpow_nonneg ht'.le _))) dist_nonneg

private theorem heat (R : Estimates K (seed S P) a) :
    ∃ W : Heat (exterior K a), ∀ t > 0, ∀ f, W.S t f = action K (seed S P) a t f := by
  let Ω := exterior K a
  have ho : IsOpen Ω := VolterraBridge.open_domain H.body a
  have exist (t : ℝ) : ∃ A : L Ω →L[ℝ] L Ω, 0 < t → ∀ f, A f = action K (seed S P) a t f := by
    by_cases ht : 0 < t
    · obtain ⟨A,hA⟩ := operator H ha t ht
      exact ⟨A,fun _ => hA⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose A hA using exist
  obtain ⟨B,hB,hlip⟩ := lip H ha R
  obtain ⟨C,hC,hsup⟩ := supremum H ha
  have choice (t : ℝ) : ∃ ev : Plane → L Ω →L[ℝ] Vec, t ∈ Ioc (0:ℝ) 1 →
      (∀ f, (fun y => ev y f) =ᵐ[dx Ω] A t f) ∧
      (∀ x ∈ closure Ω, ∀ f, ‖ev x f‖ ≤ C * t ^ (-(1/8:ℝ)) * ‖f‖) ∧
      ∀ x ∈ closure Ω, ∀ y ∈ closure Ω, ∀ f,
        dist (ev x f) (ev y f) ≤ B * t ^ (-(5/8:ℝ)) * ‖f‖ * dist x y := by
    by_cases ht : t ∈ Ioc (0:ℝ) 1
    · have ht' := ht.1
      obtain ⟨ev,he⟩ := evaluations ho (A t) (B := B * t ^ (-(5/8:ℝ)))
        (C := C * t ^ (-(1/8:ℝ))) (by positivity) (by positivity)
        (by intro f; rw [hA t ht']; exact hsup _ ht' f)
        (by intro f; rw [hA t ht']; exact hlip _ ht f)
      exact ⟨ev,fun _ => he⟩
    exact ⟨0,fun h => (ht h).elim⟩
  choose ev hev using choice
  have hc (t : ℝ) (ht : t ∈ Ioc (0:ℝ) 1) (f : L Ω) :
      ContinuousOn (fun y => ev t y f) (closure Ω) := by
    have ht' := ht.1
    have h : LipschitzOnWith ⟨B * t ^ (-(5/8:ℝ)) * ‖f‖,by positivity⟩
        (fun y => ev t y f) (closure Ω) :=
      LipschitzOnWith.of_dist_le_mul fun x hx y hy => (hev t ht).2.2 x hx y hy f
    exact h.continuousOn
  refine ⟨⟨A,ev,fun t ht => (hev t ht).1,?_,B+C,add_pos hB hC,?_,?_⟩,hA⟩
  · intro t ht x hx f
    have ht₁ : t ∈ Ioc (0:ℝ) 1 := ⟨ht.1,ht.2.trans (by norm_num)⟩
    have ht₂ : 2*t ∈ Ioc (0:ℝ) 1 := ⟨by linarith [ht.1],by linarith [ht.2]⟩
    refine on_closure ho (hc _ ht₂ f) (hc _ ht₁ (A t f)) ?_ hx
    refine ((hev _ ht₂).1 f).trans (EventuallyEq.trans ?_ ((hev _ ht₁).1 (A t f)).symm)
    rw [hA _ ht₂.1,hA _ ht.1,hA _ ht.1,composition H ha ht.1 ht.1,two_mul]
  · intro t ht x hx f
    refine ((hev _ ht).2.1 x hx f).trans ?_
    have htpos := ht.1
    gcongr
    exact le_add_of_nonneg_left hB.le
  intro t ht x hx y hy f
  refine ((hev _ ht).2.2 x hx y hy f).trans ?_
  have htpos := ht.1
  gcongr
  exact le_add_of_nonneg_right hC.le

theorem analytic (R : Estimates K (seed S P) a) :
    Nonempty (Analytic (exterior K a) ((build K S P).evolution K) a) := by
  obtain ⟨W,hW⟩ := heat H ha R
  obtain ⟨C,hC,hb⟩ := bound H ha 1 zero_lt_one
  obtain ⟨M,hM,hd⟩ := R.time
  refine ⟨⟨W,?_,?_,C+M,add_pos hC hM,?_,?_⟩⟩
  · intro s t ht f hf hs
    rw [Initial.forward,hW _ ht.1]
    exact on_good H ha ht.1 hf hs
  · intro s hs t ht f
    rw [hW _ hs.1,hW _ ht.1,hW _ (add_pos ht.1 hs.1)]
    exact composition H ha hs.1 ht.1 f
  · intro t ht f
    rw [hW _ ht.1,Lp.norm_def,Lp.norm_def,eLpNorm_congr_ae (represents H ha ht.1 f)]
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (Lp.memLp f).eLpNorm_ne_top) (hb t ht _ (Lp.memLp f))
    rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal hC.le] at h
    exact h.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hM.le) ENNReal.toReal_nonneg)
  intro t ht f
  have he : (fun r => W.S r f) =ᶠ[𝓝 t] (fun r => action K (seed S P) a r f) := by
    filter_upwards [lt_mem_nhds ht.1] with r hr
    exact hW r hr f
  obtain ⟨hd,hb⟩ := hd t ht f
  refine ⟨hd.congr_of_eventuallyEq he,?_⟩
  rw [he.deriv_eq]
  exact hb.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (le_add_of_nonneg_left hC.le) ht.1.le) (norm_nonneg _))

end Finn.StokesEight
