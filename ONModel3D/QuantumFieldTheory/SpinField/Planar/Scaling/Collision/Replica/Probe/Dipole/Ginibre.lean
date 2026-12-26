module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe.Expansion.Word
import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.Current.Blue

/-! The positive vertical field gives a ferromagnetic double graph.
Ginibre compares a product with the average of the two orientations
of the inserted word, including repeated labels. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe

open NonGaussian.Bridge StatisticalMechanics.PhaseDiagram
open Arm (labels)
open XY.Current (fourier_product fourier_product_lower)

variable {I E : Type} [Fintype I] [Fintype E] (g : Graph I E)
    (v : I → ℝ) (hv : 0 ≤ v)

include hv in
theorem insert_word_lower (P N A B : List (Bool × I)) :
    physical g v A B / mass g v * physical g v P N ≤
      insert g v P N (fun z => word (spin z) A B) := by
  have ha (p q : List (Bool × I)) : labels (p ++ q) = labels q * labels p := by
    rw [mul_comm, labels, List.map_append, List.prod_append]
    rfl
  let G := double g v hv
  have h := fourier_product_lower G.charge G.nonneg
    (labels P / labels N) (labels A / labels B)
  rw [fourier_product, div_mul_div_comm, div_div_div_eq] at h
  rw [insert_word, physical_ratio g hv, physical_fourier g v hv, physical_fourier g v hv,
    physical_fourier g v hv, ha, ha, ha, ha, mul_left_comm _ (mass g v),
    ← mul_add, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h (mass_pos g v).le

theorem response_same (i j : I) (b : Bool) :
    response g 1 i j ≤ response (double g v hv) 1 (b,i) (b,j) := by
  have h := physical_ratio_mono g le_rfl hv [(b,i)] [(b,j)]
  rw [physical_pair g 0 le_rfl, physical_pair g v hv,
    mul_div_cancel_left₀ _ (mass_pos g 0).ne', mul_div_cancel_left₀ _ (mass_pos g v).ne',
    response_zero, ite_eq_left rfl] at h
  exact h

theorem response_dipole_lower (P N : List (Bool × I)) (x y : Bool × I) :
    response (double g v hv) 1 x y * physical g v P N ≤
      insert g v P N (fun z => word (spin z) [x] [y]) := by
  have h := insert_word_lower g v hv P N [x] [y]
  rw [physical_pair g v hv, mul_div_cancel_left₀ _ (mass_pos g v).ne'] at h
  exact h

include hv in
theorem dipole_lower (P N : List (Bool × I)) (i j : I) (b : Bool) :
    response g 1 i j * physical g v P N ≤
      insert g v P N (fun z => word (spin z) [(b,i)] [(b,j)]) :=
  (mul_le_mul_of_nonneg_right (response_same g v hv i j b)
    (physical_nonneg g hv P N)).trans (response_dipole_lower g v hv P N _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Probe
