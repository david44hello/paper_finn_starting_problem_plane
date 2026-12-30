-- Copyright (C) Dave Goel 2026--now. See LICENSE.
module
public import Finn.Evolution

@[expose] public section
noncomputable section
namespace Finn

def Trajectory.scale (P : Trajectory) (c : ℝ) : Trajectory :=
  {P with v := c • P.v, F := c • P.F, lam := c * P.lam}

def Scaling (K : Set Plane) (T : Evolution) (E : Field) : Prop :=
  ∀ P : Trajectory, P.Solution K T E → ∀ c : ℝ, 0 < c → c * P.lam ≤ 1 →
    (Trajectory.scale P c).Solution K T E

end Finn
