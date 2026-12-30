-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Geometry

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal ContDiff
namespace Finn.Vorticity

/-! Lemma 5. The field used to *test* curl is Geometry.streamVelocity.
It is the negative of the paper's rotated gradient. All the derivatives
below are on smooth scalar tests, including those in the forcing term. -/

abbrev ST := ℝ × Plane
abbrev Scalar := Plane → ℝ
abbrev Probe := ST → ℝ

def slice {E : Type} (f : ST → E) (t : ℝ) := fun y => f (t, y)
def dt (f : Probe) (p : ST) := fderiv ℝ f p ((1 : ℝ), (0 : Plane))
def d (i : Fin 2) (f : Probe) (p : ST) := fderiv ℝ f p (0, axis i)
def Δs (g : Scalar) := Dx 0 (Dx 0 g) + Dx 1 (Dx 1 g)
def adj (h : ℝ → ℝ) (f : Probe) (t : ℝ) : Scalar :=
  slice (dt f) t + h t • Dx 0 (slice f t) + Δs (slice f t)

def ScalarTest (I : Set ℝ) (f : Probe) : Prop :=
  ContDiff ℝ ∞ f ∧ HasCompactSupport f ∧ tsupport f ⊆ I ×ˢ (univ : Set Plane)

def rot (f : Probe) (t : ℝ) := Geometry.streamVelocity (slice f t)

variable {f : Probe} {g k : Scalar} {I : Set ℝ} {Ω : Set Plane}
  {h : ℝ → ℝ} {v : Flow} {F : Stress}

theorem smooth_slice {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : ST → E} (ha : ContDiff ℝ ∞ a) (t : ℝ) : ContDiff ℝ ∞ (slice a t) :=
  ha.comp (contDiff_const.prodMk contDiff_id)

theorem smooth_Dx {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : Plane → E} (ha : ContDiff ℝ ∞ a) (i : Fin 2) : ContDiff ℝ ∞ (Dx i a) :=
  (ha.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_dt (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (dt f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem smooth_d (hf : ContDiff ℝ ∞ f) (i : Fin 2) : ContDiff ℝ ∞ (d i f) :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

theorem Dx_slice (hf : ContDiff ℝ ∞ f) (t : ℝ) (i : Fin 2) :
    Dx i (slice f t) = slice (d i f) t := by
  funext y
  have he := ((hf.differentiable (by simp)) (t,y)).hasFDerivAt.comp y
    ((hasFDerivAt_const (𝕜 := ℝ) t y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  change fderiv ℝ (f ∘ fun z => (t,z)) y (axis i) = _
  simp [he.fderiv, d, slice]

theorem dt_slice (hf : ContDiff ℝ ∞ f) (p : ST) :
    deriv (fun t => f (t,p.2)) p.1 = dt f p := by
  have he := ((hf.differentiable (by simp)) p).hasFDerivAt.comp p.1
    ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const (𝕜 := ℝ) p.2 p.1))
  change deriv (f ∘ fun t => (t,p.2)) p.1 = _
  simpa [dt] using he.hasDerivAt.deriv

private theorem exchange {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a : E → ℝ} (ha : ContDiff ℝ ∞ a) (x u w : E) :
    fderiv ℝ (fun z => fderiv ℝ a z u) x w =
      fderiv ℝ (fun z => fderiv ℝ a z w) x u := by
  have hd := (ha.fderiv_right (m := ∞) (by simp)).differentiable (by simp)
  simp [fderiv_clm_apply (hd x) (differentiableAt_const _),
    (ha.contDiffAt (x := x)).isSymmSndFDerivAt (by simp) w u]

theorem Dx_comm (hg : ContDiff ℝ ∞ g) (i j : Fin 2) :
    Dx i (Dx j g) = Dx j (Dx i g) :=
  funext fun y => exchange hg y _ _

theorem Dx_mul (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (i : Fin 2) :
    Dx i (g * k) = g * Dx i k + k * Dx i g := by
  funext y
  have hd := ((hg.differentiable (by simp) y).hasFDerivAt.mul
    (hk.differentiable (by simp) y).hasFDerivAt).fderiv
  simp [Dx, hd]

theorem Dx_add (hg : ContDiff ℝ ∞ g) (hk : ContDiff ℝ ∞ k) (i : Fin 2) :
    Dx i (g + k) = Dx i g + Dx i k := by
  funext y
  have hd := ((hg.differentiable (by simp) y).hasFDerivAt.add
    (hk.differentiable (by simp) y).hasFDerivAt).fderiv
  simp [Dx, hd]

theorem Dx_scale (hg : ContDiff ℝ ∞ g) (r : ℝ) (i : Fin 2) :
    Dx i (r • g) = r • Dx i g := by
  funext y
  simp [Dx, fderiv_const_smul (hg.differentiable (by simp) y)]

theorem Dx_lap (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    Dx i (Δs g) = Δs (Dx i g) := by
  unfold Δs
  rw [Dx_add (smooth_Dx (smooth_Dx hg _) _) (smooth_Dx (smooth_Dx hg _) _),
    Dx_comm (smooth_Dx hg 0) i, Dx_comm (smooth_Dx hg 1) i,
    Dx_comm hg i 0, Dx_comm hg i 1]

theorem smooth_lap (hg : ContDiff ℝ ∞ g) : ContDiff ℝ ∞ (Δs g) :=
  (smooth_Dx (smooth_Dx hg _) _).add (smooth_Dx (smooth_Dx hg _) _)

theorem Dx_adj (hf : ContDiff ℝ ∞ f) (t : ℝ) (i : Fin 2) :
    Dx i (adj h f t) = slice (dt (d i f)) t +
      h t • Dx 0 (Dx i (slice f t)) + Δs (Dx i (slice f t)) := by
  have hg := smooth_slice hf t
  have ht := smooth_slice (smooth_dt hf) t
  have he : Dx i (slice (dt f) t) = slice (dt (d i f)) t := by
    rw [Dx_slice (smooth_dt hf)]
    exact funext fun y => exchange hf (t,y) _ _
  have hb : ContDiff ℝ ∞ (h t • Dx 0 (slice f t)) := (smooth_Dx hg 0).const_smul (h t)
  have hc : ContDiff ℝ ∞ (slice (dt f) t + h t • Dx 0 (slice f t)) := ht.add hb
  rw [adj, Dx_add hc (smooth_lap hg),
    Dx_add ht hb, Dx_scale (smooth_Dx hg 0),
    he, Dx_comm hg i 0, Dx_lap hg]

theorem rot_eq (hf : ContDiff ℝ ∞ f) :
    Function.uncurry (rot f) = fun p => !₂[d 1 f p, -d 0 f p] := by
  funext p
  simp only [Function.uncurry, rot, Geometry.streamVelocity, Dx_slice hf]
  rfl

theorem smooth_rot (hf : ContDiff ℝ ∞ f) : ContDiff ℝ ∞ (Function.uncurry (rot f)) := by
  rw [rot_eq hf]
  apply contDiff_euclidean.mpr
  intro i
  fin_cases i
  · exact smooth_d hf 1
  · exact (smooth_d hf 0).neg

theorem support_rot (hf : ContDiff ℝ ∞ f) : tsupport (Function.uncurry (rot f)) ⊆ tsupport f := by
  rw [rot_eq hf]
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro p hp
  by_contra he
  apply hp
  ext i
  fin_cases i <;> simp [d, fderiv_of_notMem_tsupport ℝ he]

theorem test_rot (hf : ScalarTest I f)
    (hs : ∀ p ∈ tsupport (Function.uncurry (rot f)), p.2 ∈ Ω) : Test Ω I (rot f) :=
  ⟨smooth_rot hf.1, hf.2.1.of_isClosed_subset (isClosed_tsupport _) (support_rot hf.1),
    fun p hp => ⟨(hf.2.2 (support_rot hf.1 hp)).1, hs p hp⟩,
    fun t => Geometry.divV_streamVelocity (smooth_slice hf.1 t)⟩

theorem Dx_proj {u : Field} (hu : ContDiff ℝ ∞ u) (i j : Fin 2) (y : Plane) :
    Dx i u y j = Dx i (fun z => u z j) y := by
  have he := (EuclideanSpace.proj (𝕜 := ℝ) j).hasFDerivAt.comp y
    (hu.differentiable (by simp) y).hasFDerivAt
  exact (congrArg (fun L : Plane →L[ℝ] ℝ => L (axis i)) he.fderiv).symm

theorem Dx_rot (hg : ContDiff ℝ ∞ g) (i : Fin 2) :
    Dx i (Geometry.streamVelocity g) = fun y => !₂[Dx i (Dx 1 g) y, -Dx i (Dx 0 g) y] := by
  ext y j
  rw [Dx_proj (Geometry.smooth_streamVelocity hg)]
  fin_cases j <;> simp [Geometry.streamVelocity, Dx] <;> rfl

theorem lap_rot (hg : ContDiff ℝ ∞ g) (y : Plane) :
    lap (Geometry.streamVelocity g) y = !₂[Δs (Dx 1 g) y, -Δs (Dx 0 g) y] := by
  have he (i : Fin 2) : Dx i (Geometry.streamVelocity g) =
      Geometry.streamVelocity (Dx i g) := by
    rw [Dx_rot hg, Dx_comm hg i 1, Dx_comm hg i 0]
    rfl
  rw [lap, Fin.sum_univ_two, he 0, he 1, Dx_rot (smooth_Dx hg 0), Dx_rot (smooth_Dx hg 1),
    Dx_comm hg 1 0, Dx_comm hg 0 1]
  ext j
  fin_cases j <;> simp [Δs, Dx_comm hg 1 0]
  ring

theorem time_rot (hf : ContDiff ℝ ∞ f) (p : ST) :
    deriv (fun t => rot f t p.2) p.1 = !₂[dt (d 1 f) p, -dt (d 0 f) p] := by
  have ht : ContDiff ℝ ∞ (fun t => rot f t p.2) :=
    (smooth_rot hf).comp (contDiff_id.prodMk contDiff_const)
  have he (i : Fin 2) := ((EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt p.1
    (ht.differentiable (by simp) p.1).hasDerivAt).deriv
  have hr (t : ℝ) : rot f t p.2 = !₂[d 1 f (t,p.2), -d 0 f (t,p.2)] :=
    congrFun (rot_eq hf) (t,p.2)
  ext i
  change EuclideanSpace.proj (𝕜 := ℝ) i (deriv (fun t => rot f t p.2) p.1) = _
  rw [← he]
  fin_cases i <;> simp [Function.comp_def, hr, deriv.fun_neg, dt_slice (smooth_d hf _) p]

theorem adj_rot (hf : ContDiff ℝ ∞ f) (p : ST) :
    deriv (fun t => rot f t p.2) p.1 + h p.1 • Dx 0 (rot f p.1) p.2 + lap (rot f p.1) p.2 =
      Geometry.streamVelocity (adj h f p.1) p.2 := by
  rw [time_rot hf, rot, Dx_rot (smooth_slice hf p.1), lap_rot (smooth_slice hf p.1)]
  ext i
  fin_cases i <;> simp [Geometry.streamVelocity, Dx_adj hf, slice]
  ring

/-- Coefficients of the gradient in distributional curl. -/
def U (u : Vec) (i : Fin 2) : ℝ := if i = 0 then -u 1 else u 0

/-- Coefficients of the Hessian in distributional curl div, with F stored by columns. -/
def A (B : Tensor) (i j : Fin 2) : ℝ := -U (B j) i

def curlTerm (u : Vec) (g : Scalar) (y : Plane) : ℝ := ∑ i, U u i * Dx i g y

def forceTerm (B : Tensor) (g : Scalar) (y : Plane) : ℝ :=
  ∑ i, ∑ j, A B i j * Dx j (Dx i g) y

def balance (h : ℝ → ℝ) (v : Flow) (F : Stress) (f : Probe) (p : ST) : ℝ :=
  curlTerm (v p.1 p.2) (adj h f p.1) p.2 + forceTerm (F p.1 p.2) (slice f p.1) p.2

def Vanishes (a : ST → ℝ) : Prop := Integrable a ∧ (∫ p, a p) = 0

theorem curlTerm_eq (u : Vec) (g : Scalar) (y : Plane) :
    curlTerm u g y = inner ℝ u (Geometry.streamVelocity g y) := by
  simp [curlTerm, U, Geometry.streamVelocity, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  ring

theorem forceTerm_eq (B : Tensor) (hg : ContDiff ℝ ∞ g) (y : Plane) :
    forceTerm B g y = -pair B (grad (Geometry.streamVelocity g) y) := by
  simp [forceTerm, A, U, pair, grad, Dx_rot hg, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  ring

theorem balance_eq (hf : ContDiff ℝ ∞ f) (p : ST) :
    balance h v F f p =
      inner ℝ (v p.1 p.2) (deriv (fun t => rot f t p.2) p.1 +
        h p.1 • Dx 0 (rot f p.1) p.2 + lap (rot f p.1) p.2) -
      pair (F p.1 p.2) (grad (rot f p.1) p.2) := by
  rw [balance, curlTerm_eq, forceTerm_eq _ (smooth_slice hf _), adj_rot hf]
  rfl

private theorem balance_zero (p : ST) (hp : p ∉ tsupport f) : balance h v F f p = 0 := by
  have he : ∀ᶠ q in 𝓝 p, q ∉ tsupport f := (isClosed_tsupport _).isOpen_compl.mem_nhds hp
  have hs : slice f p.1 =ᶠ[𝓝 p.2] (fun _ => 0) :=
    ((continuous_const.prodMk continuous_id).tendsto p.2 |>.eventually he).mono
      fun _ hx => image_eq_zero_of_notMem_tsupport (f := f) hx
  have hd (i : Fin 2) {g : Scalar} (h₁ : g =ᶠ[𝓝 p.2] fun _ => 0) :
      Dx i g =ᶠ[𝓝 p.2] fun _ => 0 := by
    filter_upwards [h₁.eventuallyEq_nhds] with x hx
    simp [Dx, hx.fderiv_eq]
  have ht : slice (dt f) p.1 =ᶠ[𝓝 p.2] (fun _ => 0) := by
    filter_upwards [((continuous_const.prodMk continuous_id).tendsto p.2 |>.eventually he)] with x hx
    change (p.1,x) ∉ tsupport f at hx
    simp [slice, dt, fderiv_of_notMem_tsupport ℝ hx]
  have ha : adj h f p.1 =ᶠ[𝓝 p.2] (fun _ => 0) := by
    filter_upwards [ht, hd 0 hs, hd 0 (hd 0 hs), hd 1 (hd 1 hs)] with x h₁ h₂ h₃ h₄
    simp [adj, Δs, h₁, h₂, h₃, h₄]
  simp [balance, curlTerm, forceTerm, fun i => (hd i ha).eq_of_nhds,
    fun i j => (hd i (hd j hs)).eq_of_nhds]

/-- A scalar test may be spatially constant on the body. Only its rotated
gradient needs to be a test field. -/
theorem pressure_rot (hm : Momentum Ω I h v F) (hf : ScalarTest I f)
    (hs : ∀ p ∈ tsupport (Function.uncurry (rot f)), p.2 ∈ Ω)
    (hzero : ∀ p : ST, p.2 ∉ Ω → balance h v F f p = 0) : Vanishes (balance h v F f) := by
  have he := hm _ (test_rot hf hs)
  change Integrable _ _ ∧ (∫ p, _ ∂_) = 0 at he
  simp only [← balance_eq hf.1] at he
  have hμ : volume.prod (dx Ω) =
      (volume : Measure ST).restrict ((univ : Set ℝ) ×ˢ Ω) := by
    change volume.prod (dx Ω) = (volume.prod volume).restrict _
    rw [dx, ← Measure.prod_restrict, Measure.restrict_univ]
  rw [hμ] at he
  have hz : Function.support (balance h v F f) ⊆ (univ : Set ℝ) ×ˢ Ω :=
    fun p hp => ⟨mem_univ _, by by_contra h₀; exact hp (hzero p h₀)⟩
  exact ⟨(integrableOn_iff_integrable_of_support_subset hz).mp he.1,
    (setIntegral_eq_integral_of_forall_compl_eq_zero (Function.support_subset_iff'.mp hz)).symm.trans he.2⟩

/-- Pressure removal for arbitrary smooth space-time scalar tests supported
inside the cylinder. Both the integrability and the equality come from Momentum. -/
theorem pressure_removal (hm : Momentum Ω I h v F) (hf : ScalarTest I f)
    (hs : ∀ p ∈ tsupport f, p.2 ∈ Ω) : Vanishes (balance h v F f) :=
  pressure_rot hm hf (fun p hp => hs p (support_rot hf.1 hp))
    (fun p hp => balance_zero p (mt (hs p) hp))

end Finn.Vorticity
