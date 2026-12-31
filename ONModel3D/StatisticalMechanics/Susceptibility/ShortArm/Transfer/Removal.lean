module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer.Profile
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Clamp.Continuous
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Auxiliary.Result
import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall.Power

/-! Applying the real wall estimate to the already strengthened graph
with the opposite field removes the wall. No bound on the number of
auxiliary signs enters the choice of the input power. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer

open Filter
open ExternalField (Profile)
open PhaseDiagram.Decay.Radial (rad)

variable {N : ℕ+} {a j : Fin N} {β h : ℝ}

def Pinned (β : ℝ) (a j : Fin N) (h : ℝ) : Prop :=
  ∀ P : ℕ, ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, n ≤ r → r ≤ n^8 →
    ∀ (K : Type) [Fintype K] (w : Profile N) (J : K → ↥(box r) → ℝ),
      Wire.Data β a j h r w J → ∀ x : ↥(box r), rad x.val + n ≤ r →
      ∀ y ∈ Wire.face r, Wire.pair (Clamp.action β a j n r w J) a x y ≤ 1/(n:ℝ)^P

theorem remove (hβ : 0 ≤ β) (haj : a ≠ j) (hp : Pinned β a j h) : Pairs β a j h := by
  intro P
  obtain ⟨M,hw⟩ := Wall.power.{0} 200 P
  filter_upwards [hw,hp M,eventually_ge_atTop 2] with n hn hM hn' r hr hr' K _ w J hJ x hx y hy
  have hs : Signal.Bound a (Clamp.action β a j n r w J) := by
    rw [clamp_eq]
    exact Auxiliary.bound hβ (barrier_empty hJ haj n) hJ.nonneg
  have hz : LeeYang.mean (Clamp.action β a j n r w J) (LeeYang.bias x a) = 0 := by
    rw [clamp_eq]
    exact Auxiliary.mean_zero hβ (barrier_empty hJ haj n) hJ.nonneg x
  have hb : |(-((n:ℝ)^200))| ≤ (n:ℝ)^200 := by rw [abs_neg,abs_of_nonneg (by positivity)]
  have hu := (hn hs (Clamp.continuous_action ..) haj (face_card hn' hr') hb hz
    (hM r hr hr' K w J hJ x hx)).1 y hy
  rw [Clamp.action,Wall.cancel] at hu
  exact (le_abs_self _).trans hu

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Transfer
