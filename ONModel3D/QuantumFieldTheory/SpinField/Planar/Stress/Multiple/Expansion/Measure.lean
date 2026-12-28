module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Point.Packet
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Compact
public import Mathlib.Analysis.InnerProductSpace.LinearMap
public import Mathlib.Analysis.Normed.Operator.Basic

/-! Pairing against exterior magnetic words. The functional is fixed
while the inner width varies. Its exact norm only uses a reflected
magnetic kernel and the scale of the chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Filter Insertion.Radial
open scoped Topology ContDiff RealInnerProductSpace NNReal

open Stress.Geometry

variable {G : ScalarStressKernel 2 (Fin 2)} {Δ q t : ℝ} {n : ℕ} {x : Point 2}
    {y : Config 2 n}

def outerState (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (y : Config 2 n) : Space G Δ :=
  (∏ i, radius (inversion (y i)) ^ (2 * Δ)) • state G Δ l (inversion ∘ y)

def measure (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (q : ℝ) (x : Point 2) (y : Config 2 n) : Space G Δ →L[ℝ] ℝ :=
  innerSL ℝ (q ^ ((n:ℝ) * Δ + 3) • outerState G Δ l (magnify q (x,y)))

theorem outerState_eq (G : ScalarStressKernel 2 (Fin 2)) (Δ : ℝ) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    outerState G Δ l y = (external l hy hd).scale Δ • vector G Δ (external l hy hd) := by
  rw [vector_eq_state]
  rfl

theorem outerState_norm (hc : G.IsConformal (fun _ => Δ)) (l : Fin n → Fin 2)
    (hy : Function.Injective y) (hd : ∀ i, 1 < radius (y i)) :
    ‖outerState G Δ l y‖ = Real.sqrt (majorant G Δ l y) := by
  rw [outerState_eq G Δ l hy hd, majorant_eq G Δ l hy hd, ← inner_vector hc,
    real_inner_self_eq_norm_sq, ← mul_pow, norm_smul,
    Real.norm_of_nonneg ((external l hy hd).scale_pos Δ).le,
    Real.sqrt_sq (mul_nonneg ((external l hy hd).scale_pos Δ).le (norm_nonneg _))]

theorem measure_norm (hc : G.IsConformal (fun _ => Δ)) (hq : 0 < q)
    (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify q (x,y) i)) :
    ‖measure G Δ l q x y‖ =
      q ^ ((n:ℝ) * Δ + 3) * Real.sqrt (majorant G Δ l (magnify q (x,y))) := by
  rw [measure, innerSL_apply_norm, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hq.le _),
    outerState_norm hc l (magnify_injective (p := (x,y)) hq hy) hd]

theorem outerState_split (hc : G.IsConformal (fun _ => Δ)) (ht : 0 < t) (ht' : t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (y i)) :
    splitStress G Δ B t A 0 (.inl ∘ l) y =
      ⟪outerState G Δ l y, Shear.splitState G Δ B t A⟫ := by
  rw [move_response hc ht ht' A B l hy hd, real_inner_comm,
    outerState_eq G Δ l hy hd, real_inner_smul_right, Shear.splitState,
    dite_eq_left (And.intro ht ht'), combine, sum_inner, response]
  simp only [real_inner_smul_left, inner_vector hc]

theorem inverse_scale (hq : 0 < q) (Δ : ℝ) (n : ℕ) :
    q⁻¹ ^ (-(n : ℝ) * Δ - 3) = q ^ ((n:ℝ) * Δ + 3) := by
  rw [Real.inv_rpow hq.le, ← Real.rpow_neg hq.le]
  congr 1
  ring

theorem measure_splitState (hc : G.IsConformal (fun _ => Δ))
    (hq : 0 < q) (ht : 0 < t) (ht' : q * t < 1)
    (A : Tensor) (B : ℝ) (l : Fin n → Fin 2) (hy : Function.Injective y)
    (hd : ∀ i, 1 < radius (magnify q (x,y) i)) :
    splitStress G Δ B t A x (.inl ∘ l) y =
      measure G Δ l q x y (Shear.splitState G Δ B (q*t) A) := by
  rw [normalized_split hc hq ht ht' A B l (x,y) hy hd,
    outerState_split hc (mul_pos hq ht) ht' A B l (magnify_injective (p := (x,y)) hq hy) hd,
    inverse_scale hq, measure, innerSL_apply_apply, real_inner_smul_left]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion
end
