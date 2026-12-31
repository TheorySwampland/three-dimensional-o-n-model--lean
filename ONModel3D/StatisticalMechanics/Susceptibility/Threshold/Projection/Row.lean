module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection.Definition
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Row

/-! A dyadic row in the actual spin Hilbert space. The base scale and the
reading are fixed before the radius varies. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection

open MeasureTheory
open QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond (ball)

variable (ν : State) (N : ℕ) (U : C(SpinConfiguration 2,ℝ))

theorem radius_mono : Monotone (fun k : ℕ => (2:ℝ)^k*N) :=
  fun _ _ h => mul_le_mul_of_nonneg_right (pow_le_pow_right₀ one_le_two h) (Nat.cast_nonneg _)

def row : Line.Row (Space ν) where
  U := vec ν U
  P k := P ν ((2:ℝ)^k*N)
  tower h := P_tower ν (radius_mono N h)
  contract _ := P_contract ν _
  symmetric _ := P_inner ν _

theorem row_P (k : ℕ) : (row ν N U).P k = P ν ((2:ℝ)^k*N) := rfl

theorem row_D (k : ℕ) : (row ν N U).D k = D ν U ((2:ℝ)^k*N) := rfl

theorem row_anti : Antitone (row ν N U).D :=
  (D_anti ν U).comp_monotone (radius_mono N)

variable {N}

theorem fixed {k : ℕ} {Y : C(SpinConfiguration 2,ℝ)}
    (h : DependsOn Y (ball ((2:ℝ)^k*N) : Set Site)ᶜ) :
    (row ν N U).P k (vec ν Y) = vec ν Y :=
  P_fixed ν h

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Projection
end
