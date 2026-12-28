module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Join
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Freeze

/-! Select marks only on arms whose actual partners are in the
other exit pair. No further condition is imposed on the remaining
tails. A mark is integrated against the expenditure of its own arm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open MeasureTheory NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen measurable_seen)
open scoped ENNReal


variable {I E : Type}

/-- Lower bounds on the available times for each of the three
nonempty subsets of the two arms. -/
structure Amount (A : Finset I) (B : I → Finset I) (m : ℝ≥0∞) (q r t : I → ℝ) : Prop where
  first : m ≤ ∑ i ∈ A, ENNReal.ofReal (q i - r i)
  second : m ≤ ∑ i ∈ A, ENNReal.ofReal (r i - t i)
  both : m^2 ≤ ∑ i ∈ A, ∑ j ∈ B i, ENNReal.ofReal (q i - r i) * ENNReal.ofReal (r j - t j)

private theorem purchase {m a x : ℝ≥0∞} (hm : m ≠ 0) (hM : m ≠ ⊤) (ha : m ≤ a) :
    x ≤ m⁻¹ * (a * x) := by
  rw [← mul_assoc]
  exact le_mul_of_one_le_left zero_le
    ((ENNReal.inv_mul_cancel hm hM).symm.le.trans (mul_le_mul_right ha _))

variable [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (q : I → ℝ) (w u v : I × I)
    (A : Finset I) (B : I → Finset I) (m : ℝ≥0∞)

def untouched : Middle I := fun z _ t =>
  read g q (pair w) (pair v) * ∑ i : Bool, route g z (turn u i) (Z g) t

def doubled : Middle I := fun z r t =>
  read g 1 (pair u) (pair v) *
    ∑ i : Bool, (m^2)⁻¹ * ∑ a ∈ A, ∑ b ∈ B a,
      action g q (turn w i) (some a,some b) (Z g) z r t

def marked (s : Bool) : Middle I := fun z r t =>
  ∑ i : Bool, ∑ j : Bool, ∑ k : Bool, loose g u v i k * (m⁻¹ * ∑ a ∈ A,
    action g q (turn (get u i,get w j) s) (turn (none,some a) s)
      (seen g (single (get w (!j))) (single (get v k))) z r t)

def sample : Middle I := fun z r t =>
  (untouched g q w u v z r t + marked g q w u v A m false z r t) +
  (doubled g q w u v A B m z r t + marked g q w u v A m true z r t)

variable {q A B m} {r t : I → ℝ}

theorem doubled_le (hm : m ≠ 0) (hM : m ≠ ⊤)
    (ht : 0 ≤ t) (hT : t ≤ 1) (h : Amount A B m q r t) (z : I × I) :
    straight g z w u v t ≤ doubled g q w u v A B m z r t := by
  refine (straight_le g ht hT z w u v).trans (mul_le_mul_right
    (Finset.sum_le_sum fun i _ => ?_) _)
  refine (purchase (pow_ne_zero 2 hm) (show m^2 ≠ ⊤ by rw [sq]; exact ENNReal.mul_ne_top hM hM) h.both).trans_eq ?_
  simp only [action,tick,Finset.sum_mul,mul_assoc]

theorem marked_le (hm : m ≠ 0) (hM : m ≠ ⊤)
    (ht : 0 ≤ t) (hT : t ≤ 1) (h : Amount A B m q r t) (z : I × I) (s : Bool) :
    (if s then mixed g z w u v t else mixed g z u w v t) ≤ marked g q w u v A m s z r t := by
  refine (mixed_le g ht hT z u w v s).trans (Finset.sum_le_sum fun i _ =>
    Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun k _ => mul_le_mul_right ?_ _)
  cases s with
  | false =>
    refine (purchase hm hM h.second).trans_eq ?_
    simp only [action,turn,get,Bool.not_false,ite_true,Bool.false_eq_true,
      ite_false,tick,one_mul,Finset.sum_mul]
  | true =>
    refine (purchase hm hM h.first).trans_eq ?_
    simp only [action,turn,get,Bool.not_true,ite_true,Bool.false_eq_true,
      ite_false,tick,one_mul,Finset.sum_mul]

theorem sample_le (hm : m ≠ 0) (hM : m ≠ ⊤) (hq : q ≤ 1)
    (ht : 0 ≤ t) (hr : t ≤ q) (h : Amount A B m q r t) (z : I × I) :
    seen g (pair z + pair v) (pair w + pair u) t ≤ sample g q w u v A B m z r t := by
  have hT := hr.trans hq
  rw [draw g ht]
  exact add_le_add
    (add_le_add (straight_le g ht hr z u w v) (marked_le g w u v hm hM ht hT h z false))
    (add_le_add (doubled_le g w u v hm hM ht hT h z) (marked_le g w u v hm hM ht hT h z true))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
