module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Uncolored.Conditional

/-!
# Separating the weight of the observed edges

Only the edges crossing the observed set can read its coordinates after
the internal weight has been factored out. The same factorization holds
with a second set of angles pinned.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge LayerBridge.Twist MeasureTheory Filter

variable {V E : Type} [DecidableEq V] (S : Finset V) (x y : E → V) (J : E → ℝ)

def inside (e : E) : ℝ := if x e ∈ S ∧ y e ∈ S then J e else 0
def outside (e : E) : ℝ := if x e ∈ S ∧ y e ∈ S then 0 else J e

theorem outside_nonneg {J : E → ℝ} (hJ : 0 ≤ J) : 0 ≤ outside S x y J :=
  fun e => ite_nonneg le_rfl (hJ e)

/-- Every interaction from `S` to its complement starts or ends on `B`. -/
def Boundary (B : Finset V) : Prop :=
  ∀ e, J e ≠ 0 → ¬ (x e ∈ S ∧ y e ∈ S) →
    (x e ∈ S → x e ∈ B) ∧ (y e ∈ S → y e ∈ B)

variable [Fintype E]

theorem weight_split (a z : V → Circle) :
    graphWeight x y J (fixAngles S a z) =
      graphWeight x y (inside S x y J) a *
        graphWeight x y (outside S x y J) (fixAngles S a z) := by
  rw [graphWeight, graphWeight, graphWeight, ← Real.exp_add, ← Finset.sum_add_distrib]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases he : x e ∈ S ∧ y e ∈ S
  · simp [inside, outside, he, fixAngles]
  · simp [inside, outside, he]

variable [Fintype V]

theorem pinned_split (a : V → Circle) :
    pinned S (graphWeight x y J) a =
      graphWeight x y (inside S x y J) a * pinned S (graphWeight x y (outside S x y J)) a := by
  simp only [pinned, weight_split S x y J a, integral_const_mul]

theorem joint_split (T : Finset V) (a b : V → Circle) :
    joint S T (graphWeight x y J) a b =
      graphWeight x y (inside S x y J) a *
        joint S T (graphWeight x y (outside S x y J)) a b := by
  simp only [joint, pinned, ← fixAngles_union, weight_split S x y J a, integral_const_mul]

namespace Boundary

variable {S x y J} {B : Finset V} {a b : V → Circle}

omit [Fintype V] in
theorem weight (h : Boundary S x y J B) (he : ∀ i ∈ B, a i = b i) (z : V → Circle) :
    graphWeight x y (outside S x y J) (fixAngles S a z) =
      graphWeight x y (outside S x y J) (fixAngles S b z) := by
  rw [graphWeight, graphWeight]
  apply congrArg Real.exp
  refine Finset.sum_congr rfl fun e _ => ?_
  by_cases h0 : J e = 0
  · simp [outside, h0]
  by_cases hi : x e ∈ S ∧ y e ∈ S
  · simp [outside, hi]
  have eq (i) (hi : i ∈ S → i ∈ B) : fixAngles S a z i = fixAngles S b z i := by
    by_cases hs : i ∈ S
    · simp [fixAngles, hs, he _ (hi hs)]
    · simp [fixAngles, hs]
  rw [eq _ (h e h0 hi).1, eq _ (h e h0 hi).2]

theorem pin (h : Boundary S x y J B) (he : ∀ i ∈ B, a i = b i) :
    pinned S (graphWeight x y (outside S x y J)) a =
      pinned S (graphWeight x y (outside S x y J)) b :=
  integral_congr_ae (.of_forall (h.weight he))

theorem pair (h : Boundary S x y J B) (he : ∀ i ∈ B, a i = b i)
    (T : Finset V) (c : V → Circle) :
    joint S T (graphWeight x y (outside S x y J)) a c =
      joint S T (graphWeight x y (outside S x y J)) b c := by
  simp only [joint, pinned, ← fixAngles_union]
  exact integral_congr_ae (.of_forall fun z => h.weight he _)

end Boundary

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Arm.Uncolored
end
