module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Average

/-! Ordered rotations and products of the one-plane averages. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

def representative (L : ℕ+) (l : List (Axis N)) (a : Field N) : GroupO N :=
  (l.map fun j => Casimir.rot j.property.ne (a j / Real.sqrt L.val)).prod

def product (R : Action N d) (L : ℕ+) (v : ℝ≥0) (l : List (Axis N)) (t : ℝ) : Op d :=
  (l.map fun j => average R L v j t).prod

theorem representative_cons (L : ℕ+) (i : Axis N) (l : List (Axis N)) (a : Field N) :
    representative L (i :: l) a =
      Casimir.rot i.property.ne (a i / Real.sqrt L.val) * representative L l a := rfl

theorem product_cons (R : Action N d) (L : ℕ+) (v : ℝ≥0)
    (i : Axis N) (l : List (Axis N)) (t : ℝ) :
    product R L v (i :: l) t = average R L v i t * product R L v l t := rfl

theorem product_norm (hR : IsType R) (L : ℕ+) (v : ℝ≥0) (l : List (Axis N)) (t : ℝ) :
    ‖product R L v l t‖ ≤ 1 := by
  induction l with
  | nil => simp [product]
  | cons i l ih =>
    rw [product_cons]
    exact (norm_mul_le _ _).trans
      ((mul_le_of_le_one_left (norm_nonneg _) (average_norm hR L v i t)).trans ih)

theorem product_zero (R : Action N d) (L : ℕ+) (v : ℝ≥0) (l : List (Axis N)) :
    product R L v l 0 = 1 := by
  induction l with
  | nil => rfl
  | cons i l ih => rw [product_cons, average_zero, ih, one_mul]

theorem continuous_representative (L : ℕ+) (l : List (Axis N)) :
    Continuous (representative L l) := by
  induction l with
  | nil => exact continuous_const
  | cons i l ih =>
    exact ((Casimir.continuous_rot i.property.ne).comp
      ((show Continuous (fun a : Field N => a i) from continuous_apply i).div_const (Real.sqrt L.val))).mul ih

theorem continuous_turn (N L : ℕ+) : Continuous (turn (N := N) L) :=
  continuous_representative L (order N)

theorem representative_update (L : ℕ+) {i : Axis N} {l : List (Axis N)}
    (hi : i ∉ l) (a : Field N) (x : ℝ) :
    representative L l (Function.update a i x) = representative L l a := by
  unfold representative
  refine congrArg List.prod (List.map_congr_left fun j hj => ?_)
  rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
