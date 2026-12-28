module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Band.Path.Edge

/-! Summation of the open and closed edge comparisons in the finite random-cluster partition. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path

open Classical

namespace Network

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]

def partition (g : Network V E) (J : E → ℝ) (p : List (V × V)) : ℝ :=
  ∑ w : E → Bool, (∏ e, edge (J e) (w e)) * g.number w p

theorem partition_nonneg (g : Network V E) {J : E → ℝ} (hJ : 0 ≤ J) (p : List (V × V)) :
    0 ≤ g.partition J p :=
  Finset.sum_nonneg fun w _ =>
    mul_nonneg (Finset.prod_nonneg fun e _ => edge_nonneg (hJ e) _) (g.number_nonneg w p)

theorem continuous_partition (g : Network V E) (p : List (V × V)) :
    Continuous (fun J => g.partition J p) :=
  continuous_finsetSum _ fun w _ =>
    (continuous_finsetProd _ fun e _ => (continuous_edge (w e)).comp
      (continuous_apply e)).mul continuous_const


def without (J : E → ℝ) (e : E) (w : E → Bool) : ℝ :=
  ∏ f ∈ Finset.univ.erase e, edge (J f) (w f)

theorem without_update (J : E → ℝ) (e : E) (w : E → Bool) (b : Bool) :
    without J e (Function.update w e b) = without J e w := by
  apply Finset.prod_congr rfl
  intro f hf
  rw [Function.update_of_ne (Finset.mem_erase.mp hf).1]

def partialSum (g : Network V E) (J : E → ℝ) (p : List (V × V)) (e : E)
    (r : Bool → ℝ) : ℝ :=
  ∑ w : E → Bool, without J e w * r (w e) * g.number w p

theorem partialSum_eq (g : Network V E) (J : E → ℝ) (p : List (V × V)) (e : E) :
    g.partialSum J p e (edge (J e)) = g.partition J p := by
  unfold partialSum partition
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [without, Finset.prod_erase_mul _ _ (Finset.mem_univ _)]

theorem double_partialSum (g : Network V E) (J : E → ℝ) (p : List (V × V)) (e : E)
    (r : Bool → ℝ) :
    2 * g.partialSum J p e r =
      ∑ w : E → Bool, without J e w *
        (r false * g.number (Function.update w e false) p +
          r true * g.number (Function.update w e true) p) := by
  rw [partialSum, ← sum_edge e]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [Function.update_self, without_update, mul_add, mul_assoc]

variable {g : Network V E} {x y : V} {e : E}

theorem Ends.partial_le (he : g.Ends e x y) {J : E → ℝ} (hJ : 0 ≤ J) (z : V)
    (p : List (V × V)) :
    g.partialSum J ((x, z) :: p) e (slope (J e)) ≤ g.partition J ((y, z) :: p) := by
  rw [← partialSum_eq _ _ _ e, ← mul_le_mul_iff_right₀ zero_lt_two, double_partialSum,
    double_partialSum]
  exact Finset.sum_le_sum fun w _ =>
    mul_le_mul_of_nonneg_left (he.transfer w z p _)
      (Finset.prod_nonneg fun f _ => edge_nonneg (hJ f) _)

theorem Ends.partial_eq (he : g.Ends e x y) (J : E → ℝ) (z : V) :
    g.partialSum J [(x, z)] e (slope (J e)) = g.partition J [(y, z)] := by
  apply mul_left_cancel₀ two_ne_zero
  rw [← partialSum_eq _ _ _ e, double_partialSum, double_partialSum]
  exact Finset.sum_congr rfl fun w _ => congrArg (without J e w * ·) (he.single_transfer w z _)

end Network

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Band.Path
end
