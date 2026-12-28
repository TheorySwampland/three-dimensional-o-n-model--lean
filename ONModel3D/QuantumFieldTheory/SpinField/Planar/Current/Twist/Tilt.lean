module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Weight

/-! Move the exponential of the time-bond perturbation into the product
of transfer kernels. The total offset is the number of active bonds in
one time line times the chemical potential. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column

open StatisticalMechanics NonGaussian
open PhaseDiagram.XY.Current (internalBonds mem_internal)
open FixedCenter.Large (twist contact wedge)
open FixedCenter.Large.Cylinder (vertical edge across)
open FixedCenter.Large.Charge (halfWeight)

def turn (Ω : Finset Site) (t : ℤ) (a : ℕ → ℝ) (e : ↥(internalBonds Ω)) : ℝ :=
  if e.val.2 = 0 then a (e.val.1 0 - t).toNat else 0

def perturb (Ω : Finset Site) (t : ℤ) (a : ℕ → ℝ) (η : Pattern 2 Ω) : ℂ :=
  twist (graph Ω).left (graph Ω).right (graph Ω).coupling 0 1 (turn Ω t a) η

variable {B Ω : Finset Site} {t : ℤ} {n : ℕ}
  (hb : ∀ x ∈ B, x 0 = 0) (hΩ : Ω = Prism.column 0 B t n)

theorem turn_time (a : ℕ → ℝ) (j : Fin n) (x : ↥B) :
    turn Ω t a (timeEdge hb hΩ (j, x)) = a j := by
  change (if (0 : Fin 3) = 0 then a (place t j x.val 0 - t).toNat else 0) = _
  rw [ite_eq_left rfl, place_time hb, add_sub_cancel_left, Int.toNat_natCast]

theorem perturb_eq (a : ℕ → ℝ) (η : Pattern 2 Ω) :
    let s := rows hb hΩ η
    perturb Ω t a η = ∑ j : Fin n, (betaChi : ℂ) *
      (vertical 0 1 (a j) (s j.castSucc) (s j.succ) -
        vertical 0 1 0 (s j.castSucc) (s j.succ)) := by
  intro s
  rw [perturb, twist, sum_time hb hΩ (fun e he => by simp [turn, he]),
    sum_time hb hΩ (fun e he => by simp [turn, he])]
  simp only [turn_time, timeEdge_source, timeEdge_target]
  push_cast
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [vertical, vertical, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  change (betaChi : ℂ) * _ * (contact 0 1 (s j.castSucc x) (s j.succ x) : ℂ) +
    Complex.I * (betaChi * _ * (wedge 0 1 (s j.castSucc x) (s j.succ x) : ℂ)) = _
  simp only [edge, Real.cosh_zero, Real.sinh_zero, sub_self, zero_mul, add_zero]
  push_cast
  ring

theorem perturbed_weight (a : ℕ → ℝ) (η : Pattern 2 Ω) :
    let s := rows hb hΩ η
    Complex.exp (perturb Ω t a η) * (weight betaChi Ω 0 η : ℂ) =
      halfWeight (potential B) (s 0) * path B a n 0 s * halfWeight (potential B) (s (Fin.last n)) := by
  intro s
  rw [perturb_eq hb hΩ, ← free_path hb hΩ, path_weight, path_weight, Complex.exp_sum, mul_left_comm,
    ← Finset.prod_mul_distrib]
  refine congrArg (_ * ·) (Finset.prod_congr rfl fun j _ => ?_)
  rw [jump, jump, ← Complex.exp_add, mul_sub, Pi.zero_apply, sub_add_cancel]

theorem gradient_eq (R : ℕ) (μ : ℝ) :
    (fun e => phase R μ ((graph (standardCylinder R)).right e) -
      phase R μ ((graph (standardCylinder R)).left e)) =
      turn (standardCylinder R) (-(R : ℤ)) (across μ (R / 2) (R / 2 + span R)) := by
  funext e
  change (position R (target e.val 0) : ℝ) * μ - (position R (e.val.1 0) : ℝ) * μ = _
  rw [time_step, turn]
  by_cases hd : e.val.2 = 0
  · rw [ite_eq_left hd, ite_eq_left hd, sub_neg_eq_add, across]
    have hx := (Finset.mem_filter.mp (mem_internal.mp e.property).1).2
    rw [abs_le] at hx
    split
    · have he : position R (e.val.1 0 + 1) = position R (e.val.1 0) + 1 := by
        unfold position
        omega
      rw [he, Nat.cast_add, Nat.cast_one]
      ring
    · have he : position R (e.val.1 0 + 1) = position R (e.val.1 0) := by
        unfold position
        omega
      rw [he, sub_self]
  · rw [ite_eq_right hd, ite_eq_right hd, add_zero, sub_self]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Column
end
