module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Estimate
public import Mathlib.LinearAlgebra.Trace

/-! The averaged endomorphism and its finite-dimensional trace against
fixed left and right insertions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

def orbital (L : ℕ+) (r : ℕ) (ρ : ℝ) (R : Action N d) : Module.End ℂ (Carrier d) :=
  (∫ a, act R (turn L a) ∂law N r ρ).toLinearMap

theorem integrable_act (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) :
    Integrable (fun a => act R (turn L a)) (law N r ρ) :=
  sample_integrable hR L ((r:ℝ)/ρ).toNNReal (order N)

theorem orbital_apply (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) (x : Carrier d) :
    orbital L r ρ R x = ∫ a, R (turn L a) x ∂law N r ρ :=
  ContinuousLinearMap.integral_apply (integrable_act hR L r ρ) x

theorem orbital_norm (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ) (x : Carrier d) :
    ‖orbital L r ρ R x‖ ≤ ‖x‖ := by
  rw [orbital_apply hR]
  refine (norm_integral_le_of_norm_le_const (C := ‖x‖)
    (ae_of_all _ fun a => (hR.2.2 (turn L a) x).le)).trans ?_
  simp

def read (d : ℕ+) : Op d →L[ℂ] ℂ :=
  ((LinearMap.trace ℂ (Carrier d)).comp
    LinearMap.toContinuousLinearMap.symm.toLinearMap).toContinuousLinearMap

theorem integral_trace (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ)
    (A B : Module.End ℂ (Carrier d)) :
    (∫ a, LinearMap.trace ℂ _ (A * R (turn L a) * B) ∂law N r ρ) =
      LinearMap.trace ℂ _ (A * orbital L r ρ R * B) := by
  let S := LinearMap.toContinuousLinearMap A
  let T := LinearMap.toContinuousLinearMap B
  have hi := integrable_act hR L r ρ
  have he := (read d).integral_comp_comm ((hi.const_mul S).mul_const T)
  rw [integral_right (hi.const_mul S), integral_left hi] at he
  exact he

theorem orbital_trace (hR : IsType R) (L : ℕ+) (r : ℕ) (ρ : ℝ)
    (B : Module.End ℂ (Carrier d)) :
    (∫ a, LinearMap.trace ℂ _ (R (turn L a) * B) ∂law N r ρ) =
      LinearMap.trace ℂ _ (orbital L r ρ R * B) := by
  simpa only [one_mul] using integral_trace hR L r ρ 1 B

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
