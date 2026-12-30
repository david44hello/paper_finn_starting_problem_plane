-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.LiftMildOrbit

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff
namespace Finn.LiftMild

open EnergyTest MildWeak

/-! Reconstruct the homogeneous equation on a clock starting at the
impulse. The only PDE input in this step is the operator law for one
spatial field. The energy inequality then follows from energy testing. -/

variable {K Ω : Set Plane} {T : Evolution} {a r k : ℝ} {h : Speed} {e : Field}
  {u φ : Flow} {G : Stress}

def later (φ : Flow) (r : ℝ) : Flow := fun t => φ (t-r)
def speedAt (h : Speed) (r : ℝ) : Speed := fun x => h (x+r)

private theorem test_later (hφ : Test Ω (Ioo 0 k) φ) (r : ℝ) :
    Test Ω (Iio (k+r)) (later φ r) := by
  let f : ℝ × Plane → ℝ × Plane := fun p => (p.1-r,p.2)
  have he : Function.uncurry (later φ r) = Function.uncurry φ ∘ f := rfl
  refine ⟨hφ.1.comp ((contDiff_fst.sub contDiff_const).prodMk contDiff_snd),
    ?_,?_,fun _ _ => hφ.2.2.2 _ _⟩
  · have hF : f = Homeomorph.addRight (-r,(0 : Plane)) := by
      funext p
      apply Prod.ext <;> simp [f,sub_eq_add_neg]
    rw [he,hF]
    exact hφ.2.1.comp_homeomorph _
  · have hs : tsupport (Function.uncurry (later φ r)) ⊆
        f ⁻¹' tsupport (Function.uncurry φ) :=
      closure_minimal (fun _ h => subset_tsupport _ h)
        ((isClosed_tsupport _).preimage (by unfold f; fun_prop))
    intro p hp
    have hm := hφ.2.2.1 (hs hp)
    exact ⟨sub_lt_iff_lt_add.mp hm.1.2,hm.2⟩

private theorem adj_later (φ : Flow) (r x : ℝ) (h : Speed) :
    adj h (later φ r) (x+r) = adj (speedAt h r) φ x := by
  funext y
  simp only [adj,time,later,deriv_comp_sub_const (f := fun t => φ t y),add_sub_cancel_right,speedAt]

private theorem adm_mem (hu : Admissible Ω k u G) :
    MemLp (Function.uncurry u) 2 (cylinder Ω k) := by
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  rw [memLp_iff_eLpNorm_of_ne_zero two_ne_zero]
  suffices hf : eLpNorm (Function.uncurry u) 2 (cylinder Ω k) ^ 2 < ⊤ by
    refine lt_top_iff_ne_top.mpr fun he => ?_
    rw [he] at hf
    norm_num at hf
  rw [sq_norm hu.meas, mass, lintegral_prod _ (hu.meas.eNorm.pow_const (2 : ℕ))]
  refine lt_of_le_of_lt (b := ∫⁻ _ in Ioo (0:ℝ) k, ⨆ s ∈ Icc 0 k, kinetic Ω u s)
    (lintegral_mono_ae ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Ioo] with s hs
    have hs' := Ioo_subset_Icc_self hs
    exact (kinetic_eq (hu.mem hs')).symm.le.trans (le_biSup (kinetic Ω u) hs')
  · rw [setLIntegral_const]
    exact ENNReal.mul_lt_top hu.sup_lt (by rw [Real.volume_Ioo]; finiteness)

theorem projected_forced (hl : MildWeak.Laws K T) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hc : Continuous h) (hh : MeasurableSpeed h) (he : MemLp e 2 (dx (exterior K a)))
    (hk : 0 < k) (hu : Admissible (exterior K a) k u G)
    (hp : ∀ x > 0, u x =ᵐ[dx (exterior K a)] T.projected a h (x+r) r e) :
    Forced (exterior K a) k (speedAt h r) u 0 0 := by
  let Ω := exterior K a
  have : SFinite (dx Ω) := by unfold dx; infer_instance
  intro φ hφ
  have hd : Continuous (speedAt h r) := hc.comp (continuous_id.add continuous_const)
  have hq := (smooth_of_test hφ).adj hd
  let q := adj (speedAt h r) φ
  have hg : MemLp (Function.uncurry q) 2 (cylinder Ω k) := by
    rw [EnergyTest.cylinder,dx,Measure.prod_restrict,← Measure.volume_eq_prod]
    exact (hq.cont.memLp_of_hasCompactSupport hq.compact).restrict _
  have hv := adm_mem hu
  have hi : Integrable (fun p : ℝ × Plane => inner ℝ (u p.1 p.2) (q p.1 p.2)) (cylinder Ω k) :=
    (hv.norm.integrable_mul hg.norm).mono' (hv.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (ae_of_all _ fun _ => norm_inner_le_norm _ _)
  have heq : density (speedAt h r) u 0 0 φ =
      fun p => inner ℝ (u p.1 p.2) (q p.1 p.2) := by
    funext p
    simp [density,pair]
    rfl
  rw [heq]
  refine Kernel.on_cylinder (fun p ht => by simp [q,hq.zero ht]) hi ?_
  refine (integral_prod _ hi).trans ?_
  have hi' := (hl.projected a ha h hc hh r (k+r) (by linarith) _ (test_later hφ r) e he).2.2
  have hz : later φ r r = 0 := by
    rw [later,sub_self]
    exact (smooth_of_test hφ).probe.zero left_notMem_Ioo
  rw [hz,show pairing Ω e 0 = 0 by simp [pairing],neg_zero] at hi'
  have hi'' := (measurePreserving_add_right volume r).setIntegral_image_emb
    (measurableEmbedding_addRight r) (fun t =>
      pairing Ω (T.projected a h t r e) (adj h (later φ r) t)) (Ioo 0 k)
  rw [image_add_const_Ioo,zero_add] at hi''
  refine Eq.trans ?_ (hi''.symm.trans hi')
  exact setIntegral_congr_fun measurableSet_Ioo fun x hx => by
    change pairing Ω (u x) (q x) = _
    rw [pairing_eq_of_ae (hp x hx.1),adj_later]

theorem tested_orbit (ht : Testing K) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hh : MeasurableSpeed h) (hk : 0 < k) (hu : Admissible (exterior K a) k u G)
    (hf : Forced (exterior K a) k h u 0 0) :
    kinetic (exterior K a) u k + (∫⁻ x in Ioo 0 k, Poincare.dirichlet (exterior K a) (G x))
      ≤ kinetic (exterior K a) u 0 := by
  have hs : k ∈ Icc 0 k := ⟨hk.le,le_rfl⟩
  have he := ht a ha k hk h hh.1 (fun t => by rw [abs_of_nonneg (hh.2 t).1]; exact (hh.2 t).2)
    u 0 0 G hu MemLp.zero MemLp.zero hf k hs
  have hb := tested_bound hu hs he (c := 0) ENNReal.zero_ne_top (fun _ _ => 0) (by
    intro x y
    simp only [rate,Pi.zero_apply,pair,inner_zero_left,Finset.sum_const_zero]
    rw [zero_mul,zero_add,nonpos_iff_eq_zero,ENNReal.ofReal_eq_zero]
    linarith only [sq_nonneg (matrixSize (G x y))])
  simpa using hb

end Finn.LiftMild
