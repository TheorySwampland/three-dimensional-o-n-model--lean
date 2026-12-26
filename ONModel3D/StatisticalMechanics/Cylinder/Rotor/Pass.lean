module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Commutator

/-! Move a squared generator to the right of each later Gaussian
average. All other factors are contractions, so the errors add. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

variable {i j : Axis N}

def loss (L : ℕ+) (v : ℝ≥0) (K : ℝ) : ℝ :=
  4 * K^2 / Real.sqrt L.val * firstMoment v

theorem loss_nonneg (L : ℕ+) (v : ℝ≥0) (K : ℝ) : 0 ≤ loss L v K :=
  mul_nonneg (by positivity) (firstMoment_nonneg v)

variable {hR : IsType R}

theorem average_change (hK : Bounded hR L K) (v : ℝ≥0)
    (h : i ≠ j) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖Y hR L 0 i ^ 2 * average R L v j t - average R L v j t * Y hR L 0 i ^ 2‖ ≤
      loss L v K := by
  have hi := wave_integrable hR L v j t
  let A := Y hR L 0 i ^ 2
  unfold average
  rw [← integral_left hi, ← integral_right hi, ← integral_sub (hi.const_mul A) (hi.mul_const A)]
  refine (norm_integral_le_of_norm_le
    ((integrable_scalar v).abs.const_mul (4*K^2 / Real.sqrt L.val)) ?_).trans_eq ?_
  · refine ae_of_all _ fun x => (square_change hK h (t*x)).trans ?_
    rw [abs_mul, abs_of_nonneg ht.1]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht.2) (by positivity)
  · rw [integral_const_mul]
    rfl

theorem product_change (hK : Bounded hR L K) (v : ℝ≥0)
    {l : List (Axis N)} (hi : i ∉ l) (ht : t ∈ Set.Icc (0:ℝ) 1) :
    ‖Y hR L 0 i ^ 2 * product R L v l t - product R L v l t * Y hR L 0 i ^ 2‖ ≤
      l.length * loss L v K := by
  induction l with
  | nil => simp [product]
  | cons j l ih =>
    have hij : i ≠ j := fun e => hi (List.mem_cons.mpr (.inl e))
    have hil : i ∉ l := fun he => hi (List.mem_cons.mpr (.inr he))
    let A := Y hR L 0 i ^ 2
    let H := average R L v j t
    let P := product R L v l t
    have he : A * (H * P) - H * P * A = (A * H - H * A) * P + H * (A * P - P * A) := by
      rw [sub_mul, mul_sub, mul_assoc, mul_assoc, mul_assoc]
      abel
    rw [product_cons, he]
    refine (norm_add_le _ _).trans ?_
    refine (add_le_add ((right_contract (product_norm hR L v l t) _).trans
      (average_change hK v hij ht)) ((left_contract (average_norm hR L v j t) _).trans
        (ih hil))).trans_eq ?_
    rw [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
