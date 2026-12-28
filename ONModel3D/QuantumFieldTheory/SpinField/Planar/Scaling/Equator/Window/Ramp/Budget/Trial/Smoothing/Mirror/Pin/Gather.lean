module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin.Swap

/-! Reassemble both colors from the estimate in which the
horizontal signs are held fixed on each side. This step only
sums positive masses and does not count the sign patterns. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Gap.Arm.Uncolored
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Affinity

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E]
    {S T : Finset V} {x y : E → V} {J : E → ℝ} {L : ℝ}
    {W : (V → Circle) → ℝ}

variable {f g h k : V → V} {i j i' j' : V}

theorem mass_pos (S : Finset V) (x y : E → V) (J : E → ℝ) (a : V → Circle)
    (f g : V → V) : 0 < mass S x y J a f g :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ =>
    pinned_pos S (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _)
    Finset.univ_nonempty) Finset.univ_nonempty

theorem positive (S T : Finset V) (x y : E → V) (J : E → ℝ) (a b : V → Circle)
    (f g h k : V → V) : 0 < total S T x y J a b f g h k :=
  Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ =>
    Finset.sum_pos (fun _ _ => Finset.sum_pos (fun _ _ =>
      pinned_pos (S ∪ T) (continuous_graphWeight _ _ _) (graphWeight_pos _ _ _) _)
      Finset.univ_nonempty) Finset.univ_nonempty) Finset.univ_nonempty) Finset.univ_nonempty

theorem gather {C D : ℝ} (f g h k : V → V) (x y : E → V) (J : E → ℝ)
    (S T : Finset V)
    (hs : ∀ a b : V → Circle,
      let X := ∑ v, pinned S (graphWeight x y (outside S x y J)) (orient g a v)
      let Y := ∑ z, pinned T (graphWeight x y (outside T x y J)) (orient k b z)
      let P := ∑ v, ∑ z, even S T (graphWeight x y (outside (S ∪ T) x y J))
        (orient g a v) (orient k b z)
      P*D ≤ C*(X*Y) ∧ X*Y ≤ C*(P*D))
    (a b : V → Circle) :
    let X := mass S x y J a f g
    let Y := mass T x y J b h k
    let P := total S T x y J a b f g h k
    P*D ≤ C*(X*Y) ∧ X*Y ≤ C*(P*D) := by
  let U := graphWeight x y (outside (S ∪ T) x y J)
  let P (u w) := ∑ v, ∑ z, even S T U (angle a f g u v) (angle b h k w z)
  let X (u) := ∑ v, pinned S (graphWeight x y (outside S x y J)) (angle a f g u v)
  let Y (w) := ∑ z, pinned T (graphWeight x y (outside T x y J)) (angle b h k w z)
  have hh (u w) : P u w * D ≤ C*(X u*Y w) ∧ X u*Y w ≤ C*(P u w*D) :=
    hs (fun t => axial (a t) (u (f t))) (fun t => axial (b t) (w (h t)))
  have hp : total S T x y J a b f g h k = ∑ u, ∑ w, P u w := by
    rw [total_even]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
  have hx : mass S x y J a f g * mass T x y J b h k = ∑ u, ∑ w, X u * Y w := by
    change (∑ u, X u) * (∑ w, Y w) = _
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun _ _ => Finset.mul_sum ..
  dsimp only
  rw [hp,hx]
  simp only [Finset.sum_mul,Finset.mul_sum]
  exact ⟨Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => (hh u w).1,
    Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun w _ => (hh u w).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Pin
