module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference.Power

/-!
# Uniform remainder after dyadic elimination

The largest width sampled by the polynomial is bounded by the
original width times two to the number of distinct exponents.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference

open Filter
open scoped Topology

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

variable {h r C L : ℝ}

def price (l : List ℝ) (L : ℝ) : ℝ :=
  (l.map fun d => 1 + (2 : ℝ) ^ (-d) * (2 : ℝ) ^ L).prod

@[simp] theorem price_nil (L : ℝ) : price [] L = 1 := rfl

theorem price_cons (d : ℝ) (l : List ℝ) (L : ℝ) :
    price (d :: l) L = (1 + (2 : ℝ) ^ (-d) * (2 : ℝ) ^ L) * price l L := rfl

theorem price_pos (l : List ℝ) (L : ℝ) : 0 < price l L := by
  induction l with
  | nil => simp
  | cons d l ih => rw [price_cons]; positivity

theorem norm_applyList (l : List ℝ) {u : ℝ → E} (hh : 0 < h)
    (hr : h * 2 ^ l.length ≤ r) (hu : ∀ t, 0 < t → t ≤ r → ‖u t‖ ≤ C * t ^ L) :
    ‖applyList l u h‖ ≤ price l L * C * h ^ L := by
  induction l generalizing h with
  | nil =>
    rw [List.length_nil, pow_zero, mul_one] at hr
    simpa using hu h hh hr
  | cons d l ih =>
    rw [List.length_cons, pow_succ', ← mul_assoc] at hr
    have hr' : h * 2 ^ l.length ≤ r :=
      (mul_le_mul_of_nonneg_right (by linarith : h ≤ h * 2) (by positivity)).trans hr
    rw [applyList_cons, step, price_cons]
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ (-d))]
    refine (add_le_add (ih hh hr')
      (mul_le_mul_of_nonneg_left (ih (by positivity) hr) (by positivity))).trans_eq ?_
    rw [Real.mul_rpow hh.le (by norm_num)]
    ring

theorem norm_cancel (s : Finset ℝ) {u : ℝ → E} (v : ℝ → E)
    (hh : 0 < h) (hr : h * 2 ^ s.card ≤ r)
    (hu : ∀ t, 0 < t → t ≤ r → ‖u t - ∑ d ∈ s, t ^ d • v d‖ ≤ C * t ^ L) :
    ‖cancel s u h‖ ≤ price s.toList L * C * h ^ L := by
  have hk := norm_applyList s.toList (u := fun t => u t - ∑ d ∈ s, t ^ d • v d) hh
    (by simpa using hr : h * 2 ^ s.toList.length ≤ r) hu
  rw [applyList_sub s.toList u (fun t => ∑ d ∈ s, t ^ d • v d)] at hk
  have he := cancel_sum s v hh
  unfold cancel at *
  rwa [he, sub_zero] at hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Difference
end
