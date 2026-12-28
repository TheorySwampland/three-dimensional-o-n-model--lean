module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse.Sample

/-! The two slots of the untouched pair, the two possible marked
arms and the two double orders are counted separately. The remaining
normalization cancels at the initial clock. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse

open NonGaussian Bridge Bridge.Chain
open Bridge.Chain.Signed (seen)
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) (q : I → ℝ) (z w u v : I × I)
    (A : Finset I) (B : I → Finset I) (m : ℝ≥0∞)

def singlePrice :=
  ∑ i : Bool, ∑ k : Bool, loose g u v i k * ∑ a ∈ A,
    read g q (pair z + pair w) (pair (a,a) + pair (get u i,get v k))

def doublePrice :=
  read g 1 (pair u) (pair v) * ∑ a ∈ A, ∑ b ∈ B a,
    read g q (pair z + pair w) (pair (a,a) + pair (b,b))

def price :=
  2 * (read g q (pair z) (pair u) * read g q (pair w) (pair v)) +
    (4 * m⁻¹ * singlePrice g q z w u v A +
     2 * (m^2)⁻¹ * doublePrice g q z w u v A B)

variable {q} (H : I → Prop)

theorem cover_untouched (hq : 0 ≤ q) :
    Covers g H z q (untouched g q w u v)
      (Z g q * (2 * (read g q (pair z) (pair u) * read g q (pair w) (pair v)))) := by
  refine ((Covers.sum Finset.univ fun i _ => intact g H z u i hq).scale
    (read g q (pair w) (pair v))).mono (le_of_eq ?_)
  simp only [Fintype.sum_bool,Signed.seen,Signed.lift,read]
  ring

theorem cover_doubled (hq : 0 ≤ q) :
    Covers g H z q (doubled g q w u v A B m)
      (Z g q * (2 * (m^2)⁻¹ * doublePrice g q z w u v A B)) := by
  refine ((Covers.sum Finset.univ fun i _ => (Covers.sum A fun a _ =>
    Covers.sum (B a) fun b _ => both_marks g H z (turn w i) (a,b) hq).scale
      (m^2)⁻¹).scale (read g 1 (pair u) (pair v))).mono (le_of_eq ?_)
  simp only [Fintype.sum_bool, pair_turn, doublePrice, Signed.seen, Signed.lift, read,
    ← Finset.mul_sum]
  ring

theorem cover_marked (hq : 0 ≤ q) (s : Bool) :
    Covers g H z q (marked g q w u v A m s)
      (Z g q * (2 * m⁻¹ * singlePrice g q z w u v A)) := by
  refine (Covers.sum Finset.univ fun i _ => Covers.sum Finset.univ fun j _ =>
    Covers.sum Finset.univ fun k _ => ((Covers.sum A fun a _ =>
      one_mark g H z (turn w j) (get u i) (get v k) a s hq).scale m⁻¹).scale
        (loose g u v i k)).mono (le_of_eq ?_)
  simp only [Fintype.sum_bool, pair_turn, singlePrice, Signed.seen, Signed.lift, read,
    ← Finset.mul_sum]
  ring

theorem cover (hq : 0 ≤ q) :
    Covers g H z q (sample g q w u v A B m) (Z g q * price g q z w u v A B m) := by
  refine (((cover_untouched g z w u v H hq).add
    (cover_marked g z w u v A m H hq false)).add
    ((cover_doubled g z w u v A B m H hq).add
      (cover_marked g z w u v A m H hq true))).mono (le_of_eq ?_)
  unfold price
  ring

variable {A B m}

theorem bound (hq : 0 ≤ q) (hQ : q ≤ 1) (hm : m ≠ 0) (hM : m ≠ ⊤)
    {T : Test I} (hT : ∀ r s, s ≤ r → r ≤ q → T q r s → Amount A B m q r s) :
    two g H z q (fun z' r s =>
      if T q r s then read g s (pair z' + pair v) (pair w + pair u) else 0) ≤
      price g q z w u v A B m := by
  refine le_trans ((cover g z w u v A B m H hq).control hq ?_) ?_
  · intro i r s hs hr hr'
    split
    · rename_i ht
      exact sample_le g w u v hm hM hQ hs (hr.trans hr') (hT r s hr hr' ht) i
    rw [mul_zero]
    exact zero_le
  rw [mul_comm, ENNReal.mul_div_cancel_right (Z_pos g q).ne' (Z_top g q)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Reverse
end
