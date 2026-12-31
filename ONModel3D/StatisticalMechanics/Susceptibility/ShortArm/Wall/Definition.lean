module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Signal.Definition

/-! Add a constant real field on a finite set, keeping every
other term of the finite-volume action unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall

open LeeYang (bias continuous_bias)

variable {I : Type*} {N : ℕ+} {H : (I → Spin N) → ℝ}

def add (H : (I → Spin N) → ℝ) (j : Fin N) (S : Finset I) (b : ℝ) (σ : I → Spin N) :=
  H σ + ∑ i ∈ S, b * bias i j σ

theorem add_continuous (hH : Continuous H) (j : Fin N) (S : Finset I) (b : ℝ) :
    Continuous (add H j S b) :=
  hH.add (continuous_finsetSum _ fun i _ => (continuous_bias i j).const_mul b)

theorem cancel (H : (I → Spin N) → ℝ) (j : Fin N) (S : Finset I) (b : ℝ) :
    add (add H j S b) j S (-b) = H := by
  funext σ
  simp [add]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wall
end
