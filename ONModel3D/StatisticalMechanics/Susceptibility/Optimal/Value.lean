module

public import ONModel3D.StatisticalMechanics.Susceptibility.Bond.Definition

/-! The signed quadratic objective in xy-cft/kelvin/bond.md as a function
of the edge couplings and squared radii. The unrestricted parametrization
also permits a two-sided derivative at a constrained maximum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal

open QuantumFieldTheory.SpinField.NonGaussian.Bridge
open QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain (variance spread)
open PhaseDiagram.XY

variable {I E : Type} (g : Graph I E)

def weights (J : E → ℝ) (q : I → ℝ) (e : E) : ℝ :=
  J e * Real.sqrt (q (g.left e)) * Real.sqrt (q (g.right e))

theorem charge_eq {g' : Graph I E} (hl : g'.left = g.left) (hr : g'.right = g.right) :
    g'.charge = g.charge := by
  funext e
  rw [Graph.charge, Graph.charge, hl, hr]

variable [Fintype I] [Fintype E]

def value (f : I → ℝ) (p : (E → ℝ) × (I → ℝ)) : ℝ :=
  ∑ x, ∑ y, f x * f y * (Real.sqrt (p.2 x) * Real.sqrt (p.2 y) *
    fourier g.charge (weights g p.1 p.2) (evaluation x / evaluation y))

theorem value_eq {g' : Graph I E} (hl : g'.left = g.left) (hr : g'.right = g.right)
    (f q : I → ℝ) : value g f (g'.coupling, q) = variance g' f q := by
  have hw : g'.weaken q = weights g g'.coupling q := by
    funext e
    rw [Graph.weaken, weights, hl, hr]
  simp only [value, variance, spread, response, charge_eq g hl hr, hw, Finset.mul_sum, mul_assoc]

theorem continuous_coeff (p : Charge I) :
    Continuous fun J => coefficient g.charge J p := by
  simp only [← Current.insertion_generating, Current.generating]
  refine (Current.insertion p).continuous.comp (NormedSpace.exp_continuous.comp ?_)
  exact continuous_finsetSum _ fun d _ =>
    ((continuous_apply d.1).div_const 2).smul continuous_const

theorem continuous_fourier (p : Charge I) :
    Continuous fun J => fourier g.charge J p := by
  have hc : Continuous fun J => PhaseDiagram.XY.partition g.charge J 1 := by
    simpa only [coefficient_one] using continuous_coeff g 1
  exact (continuous_coeff g p).div hc fun J => (PhaseDiagram.XY.partition_pos _ J _).ne'

theorem continuous_value (f : I → ℝ) : Continuous (value g f) := by
  have hw : Continuous fun p : (E → ℝ) × (I → ℝ) => weights g p.1 p.2 := by
    unfold weights
    fun_prop
  unfold value
  refine continuous_finsetSum _ fun x _ => continuous_finsetSum _ fun y _ =>
    continuous_const.mul (Continuous.mul ?_ ((continuous_fourier g _).comp hw))
  fun_prop

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Optimal
end
