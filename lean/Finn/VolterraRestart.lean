-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Wake
public import Finn.VolterraSpace

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.VolterraRestart

open Window VolterraSpace

/-! ## Restart of the low-exponent Volterra flow (Lemma 2)

All Stokes identities below have zero drift and use the elapsed time.
We split the reconstruction at a positive lag, propagate the earlier
integral by a bounded linear operator, and identify the translated
first derivative by uniqueness in the original weighted solution class.
-/

variable {K Ω : Set Plane} {T : Evolution} {P : Projection} {a q u t : ℝ}
  {f g : Field} {d : Speed}

/-- An identity of Stokes profiles observed in the velocity and the two
derivative components of the Volterra construction. -/
def Agree (Ω : Set Plane) (f g : Field) : Prop :=
  ∀ j i, component j i f =ᵐ[dx Ω] component j i g

/-- For classical representatives, ordinary equality of velocities on
the open fluid suffices for all components. -/
theorem agree_of_eqOn (ho : IsOpen Ω) (he : EqOn f g Ω) : Agree Ω f g := by
  intro j i
  filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
  have h : f =ᶠ[𝓝 x] g := (ho.eventually_mem hx).mono fun _ hy => he hy
  cases j
  · exact he hx
  · simp only [component, ↓reduceIte, Dx, h.fderiv_eq]

/-- Autonomous laws at a single scale and exponent. The last law combines
invariance under projection of solenoidal data with independence of the
chosen representative. -/
structure Laws (K : Set Plane) (T : Evolution) (P : Projection) (a q : ℝ) : Prop where
  solenoidal : ∀ s : ℝ, 0 < s → ∀ f, Good (exterior K a) q f →
    Solenoidal (exterior K a) (T.forward a 0 s 0 f)
  semigroup : ∀ s t : ℝ, 0 < s → 0 < t → ∀ f, Good (exterior K a) q f →
    Agree (exterior K a) (T.forward a 0 t 0 (T.forward a 0 s 0 f)) (T.forward a 0 (s+t) 0 f)
  projected : ∀ t : ℝ, 0 < t → ∀ f g, Good (exterior K a) q f →
    g =ᵐ[dx (exterior K a)] f →
    Agree (exterior K a) (T.forward a 0 t 0 (P a g)) (T.forward a 0 t 0 f)

/-- A velocity-only version of the autonomous inputs. No derivative or
composition identity for a drift evolution is needed. -/
theorem Laws.of_eqOn (ho : IsOpen (exterior K a))
    (hs : ∀ s : ℝ, 0 < s → ∀ f, Good (exterior K a) q f →
      Solenoidal (exterior K a) (T.forward a 0 s 0 f))
    (hc : ∀ s t : ℝ, 0 < s → 0 < t → ∀ f, Good (exterior K a) q f →
      EqOn (T.forward a 0 t 0 (T.forward a 0 s 0 f)) (T.forward a 0 (s+t) 0 f) (exterior K a))
    (hp : ∀ t : ℝ, 0 < t → ∀ f, Good (exterior K a) q f →
      EqOn (T.forward a 0 t 0 (P a f)) (T.forward a 0 t 0 f) (exterior K a))
    (he : ∀ t : ℝ, 0 < t → ∀ f g, MemLp f (ENNReal.ofReal q) (dx (exterior K a)) →
      g =ᵐ[dx (exterior K a)] f →
      EqOn (T.forward a 0 t 0 (P a g)) (T.forward a 0 t 0 (P a f)) (exterior K a)) :
    Laws K T P a q :=
  ⟨hs, fun s t h₁ h₂ f hf => agree_of_eqOn ho (hc s t h₁ h₂ f hf),
    fun t ht f g hf hg => agree_of_eqOn ho ((he t ht f g hf.1 hg).trans (hp t ht f hf))⟩

theorem drift_shift (hd : Drift d) (u : ℝ) : Drift (fun r => d (u+r)) :=
  ⟨hd.1.comp (measurable_const.add measurable_id), fun _ => hd.2 _⟩

private theorem good_of_ae (hf : Good Ω q f) (he : f =ᵐ[dx Ω] g) : Good Ω q g := by
  refine ⟨hf.1.ae_eq he, ?_⟩
  intro φ hφ
  refine Eq.trans (integral_congr_ae ?_) (hf.2 φ hφ)
  filter_upwards [he] with x hx
  rw [hx]

/-- Split an absolutely integrable history, translating the later part
back to a window starting at zero. -/
private theorem split_time {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (hu : 0 < u) (ht : 0 < t) {F : ℝ → E} (hi : IntegrableOn F (Ioo 0 (u+t))) :
    IntegrableOn (fun r => F (u+r)) (Ioo 0 t) ∧
    (∫ r in Ioo 0 (u+t), F r) =
      (∫ r in Ioo 0 u, F r) + ∫ r in Ioo 0 t, F (u+r) := by
  have hut : u < u+t := lt_add_of_pos_right _ ht
  have h₁ := hi.mono_set (Ioo_subset_Ioo_right hut.le)
  have h₂ := hi.mono_set (Ioo_subset_Ioo_left hu.le)
  have hpre : (fun r => u+r) ⁻¹' Ioo u (u+t) = Ioo 0 t := by
    ext r
    simp
  have hm := measurePreserving_add_left (volume : Measure ℝ) u
  have he := (Homeomorph.addLeft u).isClosedEmbedding.measurableEmbedding
  have hshift := (hm.integrableOn_comp_preimage he).mpr h₂
  have heq := hm.setIntegral_preimage_emb he F (Ioo u (u+t))
  rw [hpre] at hshift heq
  refine ⟨hshift, ?_⟩
  have hadd := intervalIntegral.integral_add_adjacent_intervals
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hu.le).mpr h₁)
    ((intervalIntegrable_iff_integrableOn_Ioo_of_le hut.le).mpr h₂)
  rw [intervalIntegral.integral_of_le hu.le, intervalIntegral.integral_of_le hut.le,
    intervalIntegral.integral_of_le (add_pos hu ht).le] at hadd
  simp only [integral_Ioc_eq_integral_Ioo] at hadd
  rw [heq, hadd]

variable [Fact (1 ≤ ENNReal.ofReal q)] (D : Inputs K T P a q)
  {Y : ℝ → X (exterior K a) q}

/-- Passing from any solenoidal representative to the quotient operator. -/
theorem op_on_good (H : Laws K T P a q) (ht : 0 < t) (hf : Good (exterior K a) q f)
    {x : X (exterior K a) q} (hx : ⇑x =ᵐ[dx (exterior K a)] f) (j : Bool) (i : Fin 2) :
    D.op j i t x = free K T a q j i f t := by
  apply Lp.ext
  exact (D.op_ae ht j i x).trans ((H.projected t ht f x hf hx j i).trans
    (free_ae D.stokes D.lower D.upper D.scale hf ht j i).symm)

/-- Propagate a single unperturbed velocity to any output component. -/
theorem op_free (H : Laws K T P a q) (hu : 0 < u) (ht : 0 < t)
    (hf : Good (exterior K a) q f) (j : Bool) (i : Fin 2) :
    D.op j i t (free K T a q false 0 f u) = free K T a q j i f (u+t) := by
  have hs : Good (exterior K a) q (T.forward a 0 u 0 f) :=
    ⟨component_mem D.stokes D.lower D.upper D.scale hf hu false 0, H.solenoidal u hu f hf⟩
  have hx := free_ae D.stokes D.lower D.upper D.scale hf hu false 0
  rw [op_on_good D H ht hs hx]
  apply Lp.ext
  exact (free_ae D.stokes D.lower D.upper D.scale hs ht j i).trans
    ((H.semigroup u t hu ht f hf j i).trans
      (free_ae D.stokes D.lower D.upper D.scale hf (add_pos hu ht) j i).symm)

/-- Testing with gradients passes the zero normal trace and divergence
condition from the autonomous Stokes terms to the whole reconstruction. -/
theorem reconstruct_good (H : Laws K T P a q) (hd : Drift d) (hf : Good (exterior K a) q f)
    (hY : D.Solves d f Y) (hu : 0 < u) :
    Good (exterior K a) q (D.reconstruct d f Y false 0 u) := by
  let v := D.reconstruct d f Y false 0 u
  have hv := Lp.memLp v
  refine ⟨hv, ?_⟩
  intro φ hφ
  let G : Field := fun x => WithLp.toLp 2 (fun i => Dx i φ x)
  have hg : MemLp G (ENNReal.ofReal (Real.conjExponent q)) (dx (exterior K a)) := by
    apply memLp_piLp_iff.mpr
    intro i
    have hc : Continuous (Dx i φ) :=
      (hφ.1.continuous_fderiv (by simp)).clm_apply continuous_const
    exact (hc.memLp_of_hasCompactSupport (μ := volume) (hφ.2.1.fderiv_apply ℝ (axis i))).restrict _
  have he (w : Field) (x : Plane) : inner ℝ (w x) (G x) = ∑ i, w x i * Dx i φ x := by
    simp [G, PiLp.inner_apply, RCLike.inner_apply, mul_comm]
  have hzero (w : Field) (hw : Good (exterior K a) q w) (s : ℝ) (hs : 0 < s) :
      pairing (exterior K a) (component false 0 (T.forward a 0 s 0 w)) G = 0 := by
    unfold pairing
    simp_rw [he]
    exact H.solenoidal s hs w hw φ hφ
  let := (Real.HolderConjugate.conjExponent D.lower).ennrealOfReal
  have hi : Integrable (fun x => inner ℝ (v x) (G x)) (dx (exterior K a)) :=
    (hv.norm.integrable_mul hg.norm).mono'
      (hv.aestronglyMeasurable.inner hg.aestronglyMeasurable)
      (ae_of_all _ fun x => norm_inner_le_norm _ _)
  have hp := (D.tested_q hd hf hY false 0 hu G hg hi).2
  rw [hzero f hf u hu, zero_add] at hp
  change (∫ x, ∑ i, v x i * Dx i φ x ∂dx (exterior K a)) = 0
  simp_rw [← he]
  refine hp.trans (integral_eq_zero_of_ae ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [hzero _ (projection_good D.helmholtz D.lower D.scale (Y r)) _ (sub_pos.mpr hr.2),
    mul_zero, Pi.zero_apply]

/-- Propagating the velocity at u produces precisely the part of the
Duhamel formula at u+t integrated over (0,u), including the free term. -/
theorem propagate_history (H : Laws K T P a q) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (hu : 0 < u) (ht : 0 < t)
    (j : Bool) (i : Fin 2) :
    D.op j i t (D.reconstruct d f Y false 0 u) = free K T a q j i f (u+t) +
      ∫ r in Ioo 0 u, D.kernel d j i (u+t) r (Y r) := by
  have hi := D.integrable hd hf hY false 0 hu
  rw [Inputs.reconstruct, map_add, op_free D H hu ht hf,
    ← (D.op j i t).integral_comp_comm hi]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [Inputs.kernel_apply, map_smul,
    op_free D H (sub_pos.mpr hr.2) ht (projection_good D.helmholtz D.lower D.scale (Y r)),
    show u-r+t = u+t-r by ring, Inputs.kernel_apply]

/-- Restart identity before identifying the new Volterra solution. This
also verifies integrability of the translated kernel against the old solution. -/
theorem split_reconstruct (H : Laws K T P a q) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (hu : 0 < u) (ht : 0 < t)
    (j : Bool) (i : Fin 2) :
    IntegrableOn (fun r => D.kernel (fun s => d (u+s)) j i t r (Y (u+r))) (Ioo 0 t) ∧
    D.reconstruct d f Y j i (u+t) = D.op j i t (D.reconstruct d f Y false 0 u) +
      ∫ r in Ioo 0 t, D.kernel (fun s => d (u+s)) j i t r (Y (u+r)) := by
  have hs := split_time hu ht (D.integrable hd hf hY j i (add_pos hu ht))
  have he : (fun r => D.kernel d j i (u+t) (u+r) (Y (u+r))) =
      fun r => D.kernel (fun s => d (u+s)) j i t r (Y (u+r)) := by
    funext r
    rw [Inputs.kernel_apply, Inputs.kernel_apply, add_sub_add_left_eq_sub]
  rw [he] at hs
  refine ⟨hs.1, ?_⟩
  rw [propagate_history D H hd hf hY hu ht, Inputs.reconstruct, hs.2, add_assoc]

/-- The original derivative translated by u is an admissible solution
of the new equation for every representative of the restart datum. -/
theorem shift_solves (H : Laws K T P a q) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (hu : 0 < u)
    (hg : ⇑(D.reconstruct d f Y false 0 u) =ᵐ[dx (exterior K a)] g) :
    D.Solves (fun r => d (u+r)) g (fun r => Y (u+r)) := by
  refine ⟨hY.meas.comp_measurable (measurable_const.add measurable_id), ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨M, hM, hb⟩ := hY.bound (u+k) (add_pos hu hk)
    refine ⟨M, hM, fun t ht => ?_⟩
    have ht' : u+t ∈ Ioc 0 (u+k) := ⟨add_pos hu ht.1, add_le_add_right ht.2 _⟩
    refine le_trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)) (hb _ ht')
    exact Real.rpow_le_rpow ht.1.le (le_add_of_nonneg_left hu.le) (by norm_num)
  · intro t ht
    exact (split_reconstruct D H hd hf hY hu ht true 0).1
  · intro t ht
    have hm := good_of_ae (reconstruct_good D H hd hf hY hu) hg
    rw [D.first_eq hY (add_pos hu ht), (split_reconstruct D H hd hf hY hu ht true 0).2,
      op_on_good D H ht hm hg]

/-- Uniqueness on positive times identifies the derivative in the
restarted Neumann series with the translate of the original derivative. -/
theorem solution_shift (H : Laws K T P a q) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (hu : 0 < u)
    (hg : ⇑(D.reconstruct d f Y false 0 u) =ᵐ[dx (exterior K a)] g) :
    EqOn (D.solution (fun r => d (u+r)) g) (fun r => Y (u+r)) (Ioi 0) :=
  (D.eq_solution (drift_shift hd u) (good_of_ae (reconstruct_good D H hd hf hY hu) hg)
    (shift_solves D H hd hf hY hu hg)).symm

/-- The restart law holds in L^q for the velocity and each of the two
derivative components. The restart field can be any representative. -/
theorem restart_of_ae (H : Laws K T P a q) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hY : D.Solves d f Y) (hu : 0 < u)
    (hg : ⇑(D.reconstruct d f Y false 0 u) =ᵐ[dx (exterior K a)] g) (ht : 0 < t)
    (j : Bool) (i : Fin 2) :
    D.reconstruct (fun r => d (u+r)) g (D.solution (fun r => d (u+r)) g) j i t =
      D.reconstruct d f Y j i (u+t) := by
  have hm := good_of_ae (reconstruct_good D H hd hf hY hu) hg
  have he := solution_shift D H hd hf hY hu hg
  rw [(split_reconstruct D H hd hf hY hu ht j i).2, op_on_good D H ht hm hg,
    Inputs.reconstruct]
  congr 1
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with r hr
  rw [he hr.1]

/-- Composition at a positive intermediate time, at the same exponent
1 < q ≤ 2. Both evolutions are the explicit Volterra series. -/
theorem restart (H : Laws K T P a q) (hd : Drift d)
    (hf : Good (exterior K a) q f) (hu : 0 < u) (ht : 0 < t) :
    let f' : Field := D.reconstruct d f (D.solution d f) false 0 u
    let d' : Speed := fun r => d (u+r)
    D.reconstruct d' f' (D.solution d' f') false 0 t =
      D.reconstruct d f (D.solution d f) false 0 (u+t) :=
  restart_of_ae D H hd hf (D.solution_spec hd hf).1 hu ae_eq_rfl ht false 0

end Finn.VolterraRestart
