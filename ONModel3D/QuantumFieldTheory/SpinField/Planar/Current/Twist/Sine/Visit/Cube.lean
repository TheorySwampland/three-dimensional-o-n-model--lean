module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit.Terminal

/-! Third moment for the number of small windows reached by a line
from one site to the physical field. All estimates are uniform in
the inspection horizon. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit

open StatisticalMechanics Susceptibility.Average Transfer
open NonGaussian.Bridge.Sector (update_nonneg update_le)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]

def allowance (κ d C : ℝ) := 2*d^3 + 32 * (3*κ^2*C*d)^3

variable {B S : V → Finset V} {C δ κ d : ℝ} {R : Rotor V E}

theorem cube_nonneg (B : V → Finset V) : 0 ≤ cube B :=
  fun T _ => pow_nonneg (number_nonneg B T) 3

theorem cube_bound (hc : Cover B S κ d) (he : Entry R B S C δ)
    (hκ : 0 ≤ κ) (hd : 0 ≤ d) (hC : 0 ≤ C) (hδ : 0 ≤ δ)
    (hs : 12 * κ^3 * δ ≤ 1) (n : ℕ) (x : V) :
    value R n {x} x (cube B) 1 ≤ allowance κ d C * R.M x 1 := by
  have h₁ := mono (R := R) n {x} x zero_le_one
    (fun T _ y => hc.terminal_le hκ hd hC hδ hs T y)
  have h₂ := final_le he hc.inside hC hδ (P := {x}) (x := x)
    (.inl (Finset.mem_singleton_self _)) (q := 1) ⟨zero_le_one,le_rfl,fun _ _ => rfl⟩ n
  have h₃ := mono (R := R) n {x} x zero_le_one
    (fun T _ y => hc.initial_le hC hδ x T y)
  simp only [map_add,map_smul,ContinuousMap.add_apply,ContinuousMap.smul_apply,
    smul_eq_mul,value_one R n {x} x zero_le_one] at h₁ h₃
  unfold allowance
  linarith only [h₁,h₂,h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Visit
end
