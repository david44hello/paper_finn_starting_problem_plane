-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.VorticityTest

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Lemma 5. The commutator of the adjoint operator with multiplication
by ζ is first order. Moving the curl onto that commutator gives at most
two test derivatives. In particular the coefficients below make sense
for locally integrable data. -/

def outside := {y : Plane | 1 < radius y}
def annulus := {y : Plane | radius y ∈ Ioo 1 (3/2)}
def band := {y : Plane | radius y ∈ Icc (9/8) (11/8)}

structure Mask (ζ : Scalar) : Prop where
  smooth : ContDiff ℝ ∞ ζ
  inner : ∀ y, radius y ≤ 9/8 → ζ y = 0
  outer : ∀ y, 11/8 ≤ radius y → ζ y = 1
  range : ∀ y, ζ y ∈ Icc 0 1

theorem continuous_radius : Continuous radius := by unfold radius; fun_prop

theorem compact_band : IsCompact band :=
  (Geometry.isCompact_closedDisk (11/8)).of_isClosed_subset
    (isClosed_Icc.preimage continuous_radius) (fun _ hy => hy.2)

theorem band_subset : band ⊆ annulus := by
  intro y hy
  exact ⟨lt_of_lt_of_le (by norm_num) hy.1, lt_of_le_of_lt hy.2 (by norm_num)⟩

theorem exists_mask : ∃ ζ, Mask ζ := by
  have hs : Geometry.closedDisk (9/8) ⊆ disk (11/8) :=
    fun _ hy => lt_of_le_of_lt hy (by norm_num : (9/8:ℝ) < 11/8)
  obtain ⟨a, ha, hb, hsup, hone⟩ :=
    exists_contDiff_support_eq_eq_one_iff (n := ⊤)
      (show IsOpen (disk (11/8)) from isOpen_lt continuous_radius continuous_const)
      (Geometry.isCompact_closedDisk _).isClosed hs
  refine ⟨fun y => 1 - a y, contDiff_const.sub ha, fun y hy => ?_, fun y hy => ?_, fun y => ?_⟩
  · simp [(hone y).mp hy]
  · have he : y ∉ Function.support a := by rw [hsup]; exact not_lt.mpr hy
    simp [Function.notMem_support.mp he]
  · have hr := hb (mem_range_self y)
    exact ⟨sub_nonneg.mpr hr.2, sub_le_self _ hr.1⟩

variable {ζ g k : Scalar} {f : Probe} {I : Set ℝ} {Ω : Set Plane}
  {h : ℝ → ℝ} {v : Flow} {F : Stress}

theorem Mask.const_off (hz : Mask ζ) {y : Plane} (hy : y ∉ band) :
    ∃ c, ζ =ᶠ[𝓝 y] fun _ => c := by
  by_cases hi : radius y < 9/8
  · exact ⟨0, (continuous_radius.continuousAt.eventually (gt_mem_nhds hi)).mono
      fun z h₁ => hz.inner z (le_of_lt h₁)⟩
  · have ho : 11/8 < radius y := lt_of_not_ge fun hh => hy ⟨le_of_not_gt hi, hh⟩
    exact ⟨1, (continuous_radius.continuousAt.eventually (lt_mem_nhds ho)).mono
      fun z h₁ => hz.outer z (le_of_lt h₁)⟩

theorem Dx_zero {y : Plane} {c : ℝ} (hg : g =ᶠ[𝓝 y] fun _ => c) (i : Fin 2) :
    Dx i g =ᶠ[𝓝 y] fun _ => 0 := by
  filter_upwards [hg.eventuallyEq_nhds] with z he
  simp [Dx, he.fderiv_eq]

theorem Mask.support_Dx (hz : Mask ζ) (i : Fin 2) : tsupport (Dx i ζ) ⊆ band := by
  refine closure_minimal ?_ compact_band.isClosed
  intro y hy
  by_contra he
  obtain ⟨_, hh⟩ := hz.const_off he
  exact hy (Dx_zero hh i).eq_of_nhds

def cut (ζ : Scalar) (f : Probe) : Probe := (ζ ∘ Prod.snd) * f
theorem cut_slice (t : ℝ) : slice (cut ζ f) t = ζ * slice f t := rfl

theorem Mask.support_cut (hz : Mask ζ) {p : ST} (hp : p ∈ tsupport (cut ζ f)) :
    p.2 ∈ outside := by
  have hs : tsupport (cut ζ f) ⊆ {q : ST | 9/8 ≤ radius q.2} := by
    refine closure_minimal ?_ (isClosed_le continuous_const (continuous_radius.comp continuous_snd))
    intro q hq
    change 9/8 ≤ radius q.2
    by_contra! hh
    exact hq (by simp [cut, hz.inner q.2 hh.le])
  exact lt_of_lt_of_le (by norm_num : (1:ℝ) < 9/8) (hs hp)

theorem test_cut (hz : Mask ζ) (hf : ScalarTest I f) : ScalarTest I (cut ζ f) :=
  ⟨(hz.smooth.comp contDiff_snd).mul hf.1, hf.2.1.mul_left, tsupport_mul_subset_right.trans hf.2.2⟩

def comm (ζ : Scalar) (a : ℝ) : Scalar := a • Dx 0 ζ + Δs ζ

theorem smooth_comm (hz : ContDiff ℝ ∞ ζ) (a : ℝ) : ContDiff ℝ ∞ (comm ζ a) :=
  ((smooth_Dx hz 0).const_smul a).add (smooth_lap hz)

theorem dt_cut (hz : ContDiff ℝ ∞ ζ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    slice (dt (cut ζ f)) t = ζ * slice (dt f) t := by
  funext y
  have hs : ContDiff ℝ ∞ (cut ζ f) := (hz.comp contDiff_snd).mul hf
  have ht : ContDiff ℝ ∞ (fun r => f (r,y)) := hf.comp (contDiff_id.prodMk contDiff_const)
  change dt (cut ζ f) (t,y) = ζ y * dt f (t,y)
  rw [← dt_slice hs, ← dt_slice hf]
  exact deriv_const_mul (ζ y) (ht.differentiable (by simp) t)

theorem lap_mul (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) :
    Δs (g * k) = g * Δs k + Δs g * k +
      (2:ℝ) • (Dx 0 g * Dx 0 k + Dx 1 g * Dx 1 k) := by
  have hm (i : Fin 2) : ContDiff ℝ ∞ (g * Dx i k) := hg.mul (smooth_Dx hk i)
  have hn (i : Fin 2) : ContDiff ℝ ∞ (k * Dx i g) := hk.mul (smooth_Dx hg i)
  unfold Δs
  rw [Dx_mul hg hk, Dx_mul hg hk, Dx_add (hm 0) (hn 0), Dx_add (hm 1) (hn 1),
    Dx_mul hg (smooth_Dx hk 0), Dx_mul hk (smooth_Dx hg 0),
    Dx_mul hg (smooth_Dx hk 1), Dx_mul hk (smooth_Dx hg 1)]
  funext y
  simp only [Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem adj_cut (hz : ContDiff ℝ ∞ ζ) (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    adj h (cut ζ f) t = ζ * adj h f t + comm ζ (h t) * slice f t +
      (2:ℝ) • (Dx 0 ζ * Dx 0 (slice f t) + Dx 1 ζ * Dx 1 (slice f t)) := by
  rw [adj, cut_slice, dt_cut hz hf, Dx_mul hz (smooth_slice hf t),
    lap_mul hz (smooth_slice hf t)]
  funext y
  simp only [adj, comm, Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem smooth_adj (hf : ContDiff ℝ ∞ f) (t : ℝ) : ContDiff ℝ ∞ (adj h f t) :=
  ((smooth_slice (smooth_dt hf) t).add ((smooth_Dx (smooth_slice hf t) 0).const_smul
    (h t))).add (smooth_lap (smooth_slice hf t))

theorem Dx_adj_cut (hz : ContDiff ℝ ∞ ζ) (hf : ContDiff ℝ ∞ f) (t : ℝ) (i : Fin 2) :
    Dx i (adj h (cut ζ f) t) =
      Dx i (ζ * adj h f t) + (comm ζ (h t) * Dx i (slice f t) + slice f t * Dx i (comm ζ (h t))) +
      (2:ℝ) • ((Dx 0 ζ * Dx i (Dx 0 (slice f t)) + Dx 0 (slice f t) * Dx i (Dx 0 ζ)) +
        (Dx 1 ζ * Dx i (Dx 1 (slice f t)) + Dx 1 (slice f t) * Dx i (Dx 1 ζ))) := by
  have hg := smooth_slice hf t
  have hm (j : Fin 2) : ContDiff ℝ ∞ (Dx j ζ * Dx j (slice f t)) :=
    (smooth_Dx hz j).mul (smooth_Dx hg j)
  have ha : ContDiff ℝ ∞ (ζ * adj h f t) := hz.mul (smooth_adj hf t)
  have hb : ContDiff ℝ ∞ (comm ζ (h t) * slice f t) := (smooth_comm hz _).mul hg
  have hc : ContDiff ℝ ∞ (Dx 0 ζ * Dx 0 (slice f t) + Dx 1 ζ * Dx 1 (slice f t)) :=
    (hm 0).add (hm 1)
  have he : ContDiff ℝ ∞ (ζ * adj h f t + comm ζ (h t) * slice f t) := ha.add hb
  have hd : ContDiff ℝ ∞ ((2:ℝ) • (Dx 0 ζ * Dx 0 (slice f t) + Dx 1 ζ * Dx 1 (slice f t))) :=
    hc.const_smul (2:ℝ)
  rw [adj_cut hz hf, Dx_add he hd, Dx_add ha hb, Dx_mul (smooth_comm hz _) hg,
    Dx_scale hc, Dx_add (hm 0) (hm 1), Dx_mul (smooth_Dx hz 0) (smooth_Dx hg 0),
    Dx_mul (smooth_Dx hz 1) (smooth_Dx hg 1)]

theorem Dx_Dx_mul (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (i j : Fin 2) :
    Dx j (Dx i (g * k)) =
      (g * Dx j (Dx i k) + Dx i k * Dx j g) + (k * Dx j (Dx i g) + Dx i g * Dx j k) := by
  have ha : ContDiff ℝ ∞ (g * Dx i k) := hg.mul (smooth_Dx hk i)
  have hb : ContDiff ℝ ∞ (k * Dx i g) := hk.mul (smooth_Dx hg i)
  rw [Dx_mul hg hk, Dx_add ha hb, Dx_mul hg (smooth_Dx hk i), Dx_mul hk (smooth_Dx hg i)]

/-! The multi-index of order two is stored as an ordered pair. Thus the
two off-diagonal entries are added when using commuting derivatives. -/

def b₀ (ζ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (t : ℝ) (y : Plane) : ℝ :=
  curlTerm (v t y) (comm ζ (h t)) y + forceTerm (F t y) ζ y

def b₁ (ζ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (i : Fin 2) (t : ℝ) (y : Plane) : ℝ :=
  -(U (v t y) i * comm ζ (h t) y + 2 * curlTerm (v t y) (Dx i ζ) y +
    ∑ j, (A (F t y) i j + A (F t y) j i) * Dx j ζ y)

def b₂ (ζ : Scalar) (v : Flow) (i j : Fin 2) (t : ℝ) (y : Plane) : ℝ :=
  2 * U (v t y) i * Dx j ζ y

def cutForce (ζ : Scalar) (F : Stress) : Stress := fun t y => ζ y • F t y

def errors (ζ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress)
    (g : Scalar) (t : ℝ) (y : Plane) : ℝ :=
  b₀ ζ h v F t y * g y - (∑ i, b₁ ζ h v F i t y * Dx i g y) +
    ∑ i, ∑ j, b₂ ζ v i j t y * Dx i (Dx j g) y

theorem support_of_zero_off {g : Scalar} (hg : ∀ y ∉ band, g y = 0) : tsupport g ⊆ band :=
  closure_minimal (fun y hy => by by_contra he; exact hy (hg y he)) compact_band.isClosed

theorem Mask.support_b₀ (hz : Mask ζ) (h : ℝ → ℝ) (v : Flow) (F : Stress) (t : ℝ) :
    tsupport (b₀ ζ h v F t) ⊆ band := by
  apply support_of_zero_off
  intro y hy
  obtain ⟨_, he⟩ := hz.const_off hy
  have hc : comm ζ (h t) =ᶠ[𝓝 y] fun _ => 0 := by
    filter_upwards [Dx_zero he 0, Dx_zero (Dx_zero he 0) 0, Dx_zero (Dx_zero he 1) 1]
      with z hz₀ h₁ h₂
    simp [comm, Δs, hz₀, h₁, h₂]
  simp [b₀, curlTerm, forceTerm, fun i => (Dx_zero hc i).eq_of_nhds,
    fun i j => (Dx_zero (Dx_zero he i) j).eq_of_nhds]

theorem Mask.support_b₁ (hz : Mask ζ) (h : ℝ → ℝ) (v : Flow) (F : Stress) (i : Fin 2) (t : ℝ) :
    tsupport (b₁ ζ h v F i t) ⊆ band := by
  apply support_of_zero_off
  intro y hy
  obtain ⟨_, he⟩ := hz.const_off hy
  simp [b₁, curlTerm, comm, Δs, fun j => (Dx_zero he j).eq_of_nhds,
    fun j k => (Dx_zero (Dx_zero he j) k).eq_of_nhds]

theorem Mask.support_b₂ (hz : Mask ζ) (v : Flow) (i j : Fin 2) (t : ℝ) :
    tsupport (b₂ ζ v i j t) ⊆ band := by
  apply support_of_zero_off
  intro y hy
  have hh : y ∉ tsupport (Dx j ζ) := fun he => hy (hz.support_Dx j he)
  simp [b₂, image_eq_zero_of_notMem_tsupport hh]

def cutBalance (ζ : Scalar) (h : ℝ → ℝ) (v : Flow) (F : Stress) (f : Probe) (p : ST) :=
  curlTerm (v p.1 p.2) (ζ * adj h f p.1) p.2 +
    forceTerm (cutForce ζ F p.1 p.2) (slice f p.1) p.2 +
    errors ζ h v F (slice f p.1) p.1 p.2

set_option maxHeartbeats 800000 in
theorem commutator (hz : ContDiff ℝ ∞ ζ) (hf : ContDiff ℝ ∞ f) :
    balance h v F (cut ζ f) = cutBalance ζ h v F f := by
  funext p
  simp only [balance, cutBalance, errors, b₀, b₁, b₂, curlTerm, forceTerm,
    Dx_adj_cut hz hf, cut_slice, Dx_Dx_mul hz (smooth_slice hf _), Fin.sum_univ_two,
    Pi.add_apply, Pi.mul_apply, Pi.smul_apply, smul_eq_mul]
  have he (i j : Fin 2) : A (cutForce ζ F p.1 p.2) i j = ζ p.2 * A (F p.1 p.2) i j := by
    simp [A, U, cutForce]
  simp only [he]
  ring

/-- The weak equation for ζ curl v. All derivatives have been transferred to
the test. The drift need not be differentiable, nor either of the data. -/
theorem cut_equation (hm : Momentum Ω I h v F) (ho : outside ⊆ Ω)
    (hz : Mask ζ) (hf : ScalarTest I f) : Vanishes (cutBalance ζ h v F f) := by
  rw [← commutator hz.smooth hf.1]
  exact pressure_removal hm (test_cut hz hf) fun _ hp => ho (hz.support_cut hp)

end Finn.Vorticity
