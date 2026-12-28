module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Power

/-!
# Successive special conformal derivatives

A general parameter is expanded along the coordinate axes. The order
of the derivatives is explicit and requires no commutation lemma.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {F G : Config 2 m → ℝ} {y : Config 2 m}

def differential (Δ : ℝ) (b : Point 2) (F : Config 2 m → ℝ) (y : Config 2 m) : ℝ :=
  ∑ i, b i * act Δ i F y

def actions (Δ : ℝ) (bs : List (Point 2)) (F : Config 2 m → ℝ) : Config 2 m → ℝ :=
  bs.foldr (differential Δ) F

def size (bs : List (Point 2)) : ℝ := (bs.map norm).prod

theorem size_nonneg (bs : List (Point 2)) : 0 ≤ size bs := by
  induction bs with
  | nil => exact zero_le_one
  | cons b bs ih => exact mul_nonneg (norm_nonneg _) ih

theorem axis_norm (i : Fin 3) : ‖axis (d := 2) i‖ = 1 := by
  apply le_antisymm
  · refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j => ?_
    by_cases h : j = i <;> simp [axis,h]
  · simpa [axis] using norm_le_pi_norm (axis (d := 2) i) i

theorem size_axis (k : ℕ) (i : Fin 3) : size (List.replicate k (axis i)) = 1 := by
  simp [size,axis_norm]

theorem differential_axis (Δ : ℝ) (i : Fin 3) (F : Config 2 m → ℝ) :
    differential Δ (axis i) F = act Δ i F := by
  funext x
  simp [differential,axis,Pi.single_apply]

@[simp] theorem actions_nil (Δ : ℝ) (F : Config 2 m → ℝ) : actions Δ [] F = F := rfl

theorem actions_cons (Δ : ℝ) (b : Point 2) (bs : List (Point 2)) (F : Config 2 m → ℝ) :
    actions Δ (b::bs) F = differential Δ b (actions Δ bs F) := rfl

theorem actions_axis (Δ : ℝ) (i : Fin 3) (k : ℕ) (F : Config 2 m → ℝ) :
    actions Δ (List.replicate k (axis i)) F = power Δ i k F := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, actions_cons, differential_axis, ih, power_succ]

theorem differential_congr (Δ : ℝ) (b : Point 2) (h : F =ᶠ[𝓝 y] G) :
    differential Δ b F y = differential Δ b G y := by
  simp only [differential,act,h.fderiv_eq,h.eq_of_nhds]

theorem differential_smul (Δ : ℝ) (b : Point 2) (u : ℝ) (F : Config 2 m → ℝ)
    (y : Config 2 m) :
    differential Δ b (u • F) y = u * differential Δ b F y := by
  simp only [differential,act,fderiv_const_smul_field,Pi.smul_apply,
    smul_apply,smul_eq_mul,Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
