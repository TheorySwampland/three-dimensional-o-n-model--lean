module

public import ONModel3D.StatisticalMechanics.Susceptibility.Board.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Graph
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Plane.Bound

/-! The conditional XY cosine in a fixed plane as a bridge response.
The two endpoint radii are retained outside the angular graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit

open PhaseDiagram FixedCenter.Large
open QuantumFieldTheory.SpinField.NonGaussian
open Bridge

variable {N : ℕ+} {V E : Type} {i j : Fin N} {u v : E → V} {J : E → ℝ}

def graph (u v : E → V) (i j : Fin N) (hJ : ∀ e, 0 ≤ J e) (σ : V → Spin N) : Bridge.Graph V E :=
  ⟨u, v, Plane.edgeCoupling i j u v J σ, Plane.edgeCoupling_nonneg hJ σ⟩

variable [Fintype V] [Fintype E]

theorem weight (hJ : ∀ e, 0 ≤ J e) (σ : V → Spin N) (z : V → Circle) :
    XY.angleWeight (Plane.charge u v) (Plane.coupling i j u v J 0 σ) 1 z =
      XY.angleWeight (graph u v i j hJ σ).charge (graph u v i j hJ σ).coupling 1 z := by
  rw [XY.angleWeight, XY.angleWeight, Fintype.sum_sum_type]
  simp only [Plane.coupling, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, zero_mul,
    Finset.sum_const_zero, add_zero]
  rfl

theorem polar_eq (hJ : ∀ e, 0 ≤ J e) (x y : V) (σ : V → Spin N) :
    Board.polar u v i j J x y σ = Plane.radius i j (σ x) * Plane.radius i j (σ y) *
      response (graph u v i j hJ σ) 1 x y := by
  rw [Board.polar, response_one, XY.fourier_eq, Plane.bracket]
  simp only [XY.angleAverage, XY.partition, weight hJ, XY.realTest, ContinuousMap.coe_mk, mul_one]
  rfl

theorem nonneg (_hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x y : V) (σ : V → Spin N) :
    0 ≤ Board.polar u v i j J x y σ := by
  rw [polar_eq hJ]
  exact mul_nonneg (mul_nonneg (Plane.radius_nonneg _) (Plane.radius_nonneg _))
    (response_nonneg _ _ _ _)

theorem le_one (_hij : i ≠ j) (hJ : ∀ e, 0 ≤ J e) (x y : V) (σ : V → Spin N) :
    Board.polar u v i j J x y σ ≤ 1 := by
  have h : response (graph u v i j hJ σ) 1 x y ≤ 1 := by
    simpa using response_le (graph u v i j hJ σ) 1 x y
  rw [polar_eq hJ]
  refine (mul_le_of_le_one_right (mul_nonneg (Plane.radius_nonneg _)
    (Plane.radius_nonneg _)) h).trans ?_
  exact (mul_le_of_le_one_left (Plane.radius_nonneg _) (Plane.radius_le_one _)).trans
    (Plane.radius_le_one _)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Exit
end
