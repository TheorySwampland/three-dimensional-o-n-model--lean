module

public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Shift
public import ONModel3D.StatisticalMechanics.LayerBridge.Twist.Orthogonal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Boundary

/-! Phase gradients on a graph and the quarter turn for orthogonal
pinning, ising-ii/annulus/twist.md, lines 118–125, and os/vector/bridge.md,
lines 54–59. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist

open PhaseDiagram

theorem quarter_exp : Circle.exp (Real.pi / 2) = quarter := by
  apply Circle.ext
  rw [Circle.coe_exp, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.exp_pi_div_two_mul_I,
    coe_quarter]

variable {I E : Type}

def edgeCharge (x y : E → I) (e : E) : XY.Charge I :=
  XY.evaluation (x e) / XY.evaluation (y e)

theorem edgeCharge_apply (x y : E → I) (e : E) (v : I → Circle) :
    edgeCharge x y e v = v (x e) / v (y e) := rfl

variable [Fintype E]

theorem graphWeight_eq (x y : E → I) (J : E → ℝ) :
    graphWeight x y J = XY.angleWeight (edgeCharge x y) J 1 := by
  funext v
  simp only [graphWeight, XY.angleWeight, edgeCharge_apply, Pi.one_apply, mul_one]

variable [Fintype I] [DecidableEq I]

theorem pinned_graph_gradient (S : Finset I) (x y : E → I) {J : E → ℝ} (hJ : 0 ≤ J)
    (t : I → ℝ) :
    pinned S (graphWeight x y J) 1 ≤ Real.exp ((∑ e, J e * (t (x e) - t (y e))^2) / 2) *
      pinned S (graphWeight x y J) (fun i => Circle.exp (t i)) := by
  rw [graphWeight_eq]
  exact pinned_gradient S (edgeCharge x y) hJ (fun i => Circle.exp (t i))
    (fun e => t (x e) - t (y e)) (fun e => (Circle.exp_sub _ _).symm)

theorem pinned_graph_const (S : Finset I) (x y : E → I) (J : E → ℝ) (a : Circle) :
    pinned S (graphWeight x y J) (fun _ => a) = pinned S (graphWeight x y J) 1 := by
  rw [graphWeight_eq]
  simpa only [mul_one] using pinned_mul_const S (edgeCharge x y) J 1 a
    (fun e => div_self' a)

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Twist
end
