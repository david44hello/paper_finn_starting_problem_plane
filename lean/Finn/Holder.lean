-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.HolderPower
public import Finn.HolderLinear

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal
namespace Finn.Holder
open TranslateLimit

/-! Section 5, late regularity and the compactness of translates. The
fixed-domain constants are allowed to depend on a. All identities involving
an unregularized velocity are slice-wise almost everywhere. -/

variable {K : Set Plane} {T : Evolution} {P : Window.Projection}
  {E : Field} {v : Flow} {a : ℝ} {h : Speed}

/-- When the linear energy-class formula is available, every unit window
ending at or after 2 can use the unit-drive evolution directly. The
constant depends on X and the lift, with no finite-time energy term. -/
theorem uniform_top_of_linear (hK : Body K) (hE : Lift E) (ha : a ∈ Ioc (0:ℝ) (1/4))
    (hl : RestartNorm.LinearMild K T) (hh : Start h)
    (hv : WeakSolution (exterior K a) E h 0 v) (hx : flowSize (exterior K a) v < ⊤)
    (c : Endpoint (exterior K a) T a E) :
    let M := flowSize (exterior K a) v
    Uniform (exterior K a) v 2 ⊤ (c.bound M (4 * (M * M))) := by
  let Ω := exterior K a
  have ho : IsOpen Ω :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  have p (r : ℝ) (hr : 1 ≤ r) : Slice Ω E (v r) (flowSize Ω v) :=
    slice (Far.far_subset_exterior hK ha) hh hv hr EventuallyEq.rfl
  have hb : MeasurableSpeed unitDrive := ⟨measurable_const,fun _ => ⟨zero_le_one,le_rfl⟩⟩
  refine ⟨c.finite hE hx (by finiteness),?_⟩
  intro t ht
  have hs : 1 ≤ t-1 := by linarith
  exact c.oneUnit ho hE hb (by ring) hx (by finiteness) (p _ hs) (p _ (by linarith)).two
    (F := negativeProduct v v) (fun r hr => (p _ (hs.trans hr.1.le)).stress hx)
    (fun _ hg => RestartNorm.translate_formula hK hl hE ha hh hv hs (by linarith) hg)

/-- Interface for separate late mild and weak Stokes formulas. LateMild
starts at 3. The zero-drift identity also covers [1,4], as required to
obtain a closed interval of Hölder continuity starting at 3. -/
theorem lateHolder (hK : Body K) (hE : Lift E)
    (hm : LateMild K T E) (hw : Window K T) (hp : Window.Helmholtz K P)
    (hid : Smoothing.Projected K T P)
    (hS : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ h, Start h → ∀ v, WeakSolution (exterior K a) E h 0 v →
      flowSize (exterior K a) v < ⊤ → StokesMild (exterior K a) T a E v)
    (hf : ∀ a ∈ Ioc (0:ℝ) (1/4), Domains (exterior K a) T a) :
    LateHolder K E := by
  intro a ha h hh v hv hx
  exact regular_of_stokes hK hE ha hw hp hid hm hh hv hx (hS a ha h hh v hv hx) (hf a ha)

/-- An explicit exponent on the closed time interval, for one fixed
obstacle scale and one solution from rest. -/
theorem eighth_of_linear (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Smoothing.Projected K T P)
    (hc : Window.Composition K T) (hl : RestartNorm.LinearMild K T)
    (ha : a ∈ Ioc (0:ℝ) (1/4)) (hf : StokesPowers (exterior K a) T a)
    (hh : Start h) (hv : WeakSolution (exterior K a) E h 0 v)
    (hx : flowSize (exterior K a) v < ⊤) :
    ∃ V : Flow, (∀ t ≥ (3:ℝ), v t =ᵐ[dx (exterior K a)] V t) ∧
      ∃ C : ℝ≥0, HolderOnWith C (1/8) (Function.uncurry V) (Ici 3 ×ˢ closure (exterior K a)) := by
  obtain ⟨c⟩ := endpoint hw hp hid ha hE
  have hi := uniform_top_of_linear hK hE ha hl hh hv hx c
  obtain ⟨_,⟨d⟩⟩ := uniform_q hK hE ha hh hv hx hi (by norm_num : (4:ℝ≥0∞) ≤ 8)
  obtain ⟨p⟩ := load hp hid ha hE
  obtain ⟨X,Y,gx,sx,gy,sy,cx,tx,⟨A⟩⟩ := domains_of_window hw hc ha hf
  have ho : IsOpen (exterior K a) :=
    (hK.2.2.1.image (show Continuous (fun y : Plane => a • y) by fun_prop)).isClosed.isOpen_compl
  exact ⟨_,A.eighth p d ho hE (stokes_of_linear hK hl hE ha hh hv)⟩

/-- The common linear weak-to-mild input gives both mild formulas.
The velocity estimates in Powers and composition give the divergence
estimate in the fractional domain. -/
theorem lateHolder_of_linear (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hp : Window.Helmholtz K P) (hid : Smoothing.Projected K T P)
    (hc : Window.Composition K T) (hl : RestartNorm.LinearMild K T)
    (hf : ∀ a ∈ Ioc (0:ℝ) (1/4), StokesPowers (exterior K a) T a) :
    LateHolder K E := by
  intro a ha h hh v hv hx
  obtain ⟨V,he,C,hC⟩ := eighth_of_linear hK hE hw hp hid hc hl ha (hf a ha) hh hv hx
  exact ⟨V,he,C,1/8,by norm_num,hC⟩

/-- Feed the resulting representative and the original mild solution into
the existing compactness and passage-to-the-limit proof. -/
theorem compactness_of_linear (hK : Body K) (hE : Lift E) (hw : Window K T)
    (hg : Window.LowGradient K T) (hp : Window.Helmholtz K P)
    (hd : Window.Duality K T P) (hid : Smoothing.Projected K T P)
    (hc : Window.Composition K T) (hl : RestartNorm.LinearMild K T)
    (hf : ∀ a ∈ Ioc (0:ℝ) (1/4), StokesPowers (exterior K a) T a)
    (hP : ∀ a ∈ Ioc (0:ℝ) (1/4), ∀ s t, s < t → ∀ f, MemLp f 4 (dx (exterior K a)) →
      T.projected a unitDrive t s f =ᵐ[dx (exterior K a)] T.forward a unitDrive t s (P a f))
    (hT : ∀ a ∈ Ioc (0:ℝ) (1/4), Translate.Autonomous K T a) :
    TranslateCompactness K T E :=
  translateCompactness_of_duality hK hE
    (lateHolder_of_linear hK hE hw hp hid hc hl hf)
    (RestartNorm.lateMild_of_linear hK hl hE) hw hg hp hd hP hT

end Finn.Holder
