module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor.Tail
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Taylor's formula for actual normalized finite predictions.
Small conditional moments control the true denominator along the
segment. On the other reports the prediction itself is bounded,
so their cost is charged to the same high moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor

open UniqueCFT.Report Finset PowerSeries

variable {Ω : Type*} [Fintype Ω] {q : Law Ω} {L X : Ω → ℝ}
    {δ t : ℝ} {m n d : ℕ}

theorem small (hX : ∀ x, |X x| ≤ |L x|^d) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hu : δ ≤ 1/4) (hm : moment q L m ≤ δ^m) (hn : n+1+d ≤ m) :
    |actual q L X t - value t n (response q L X)| ≤
      (7 * 3^(n+1) * (n+2:ℝ)) * δ^(n+1+d) := by
  let z := normal q L t
  let B := (n+2:ℝ) * ((3+z) * δ^(n+1+d))
  have hz : 1/2 ≤ z := normal_lower ht hδ hu hm (by omega)
  have hp : 0 < z := normal_pos q L t
  have hs (i : ℕ) (hi : i ∈ range (n+1)) :
      |coeff i (rescale t (response q L X)) * tail q L 1 t (n-i)| ≤ (2*3^i) * B := by
    rw [mem_range] at hi
    have hb := tail_bound (X := (1 : Ω → ℝ)) (d := 0) (n := n-i) (fun _ => by simp)
      ht hδ hm (by omega)
    rw [Nat.add_zero] at hb
    have hle : ((n-i:ℕ):ℝ) + 2 ≤ (n:ℝ)+2 := by gcongr; omega
    rw [abs_mul]
    refine (mul_le_mul (scaled_bound hX ht hδ hm (show i+d ≤ m by omega))
      (hb.trans (mul_le_mul_of_nonneg_right hle (by change 0 ≤ (3+z) * _; positivity)))
      (abs_nonneg _) (by positivity)).trans_eq ?_
    have he : δ^(n+1+d) = δ^(i+d) * δ^(n-i+1) := by
      rw [← pow_add,show i+d+(n-i+1) = n+1+d by omega]
    unfold B z
    rw [he]
    ring
  apply le_of_mul_le_mul_left _ hp
  change normal q L t * |_ - _| ≤ _
  rw [← abs_of_pos (normal_pos q L t),← abs_mul,identity]
  refine (abs_sub _ _).trans ((add_le_add (tail_bound hX ht hδ hm hn)
    ((abs_sum_le_sum_abs _ _).trans (sum_le_sum hs))).trans ?_)
  change B + ∑ i ∈ range (n+1), 2 * 3^i * B ≤ _
  rw [← sum_mul,← one_add_mul,cost]
  have hc : 3+z ≤ 7*z := by linarith only [hz]
  unfold B
  calc
    _ ≤ 3^(n+1) * ((n+2:ℝ) * ((7*z) * δ^(n+1+d))) := by gcongr
    _ = _ := by ring

theorem raise (hu : 1/4 ≤ δ) (hn : n ≤ m) : δ^n ≤ 4^m * δ^m := by
  have hp : 1 ≤ 4*δ := by linarith
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by linarith : 0 ≤ δ) (by linarith : δ ≤ 4*δ) n).trans
    (pow_le_pow_right₀ hp hn)

theorem large (hX : ∀ x, |X x| ≤ |L x|^d) (ht : t ∈ Set.Icc (0:ℝ) 1)
    (hδ : 0 < δ) (hu : 1/4 ≤ δ) (hm : moment q L m ≤ δ^m)
    {k : ℕ} (hn : n+d ≤ k) (hk : k ≤ m) :
    |value t n (response q L X)| ≤ (3^(n+1) * 4^k) * δ^k := by
  unfold value WordJet.read
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have hs (i : ℕ) (hi : i ∈ range (n+1)) :
      |coeff i (rescale t (response q L X))| ≤ (2*3^i) * (4^k * δ^k) := by
    rw [mem_range] at hi
    exact (scaled_bound hX ht hδ hm (by omega : i+d ≤ m)).trans
      (mul_le_mul_of_nonneg_left (raise hu (by omega)) (by positivity))
  refine (sum_le_sum hs).trans ?_
  rw [← sum_mul,mul_assoc,← cost (n+1)]
  exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem actual_bound (hX : ∀ x, |X x| ≤ 1) (q : Law Ω) (L : Ω → ℝ) (t : ℝ) :
    |actual q L X t| ≤ 1 := by
  rw [actual,abs_div,abs_of_pos (normal_pos q L t),div_le_one (normal_pos q L t),numerator]
  refine (q.abs_mean_le _).trans (q.mean_mono fun x => ?_)
  rw [abs_mul,abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (hX x)

def ratioCost (n : ℕ) := 7 * 3^(n+1) * (n+2:ℝ) + (1 + 3^(n+1)) * 4^(n+1)

theorem quotient (hX : ∀ x, |X x| ≤ 1)
    (hδ : 0 < δ) (hm : moment q L m ≤ δ^m) (hn : n+1 ≤ m) :
    |actual q L X 1 - WordJet.read n (response q L X)| ≤ ratioCost n * δ^(n+1) := by
  have ht : (1:ℝ) ∈ Set.Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have hx : ∀ x, |X x| ≤ |L x|^0 := fun x => (hX x).trans_eq (pow_zero _).symm
  have he : value 1 n (response q L X) = WordJet.read n (response q L X) := by
    rw [value,rescale_one]; rfl
  rw [← he,ratioCost,add_mul]
  rcases le_total δ (1/4) with hu | hu
  · exact le_add_of_le_of_nonneg (small hx ht hδ hu hm hn) (by positivity)
  refine le_add_of_nonneg_of_le (by positivity) ((abs_sub _ _).trans ?_)
  rw [add_mul,add_mul,one_mul]
  exact add_le_add ((actual_bound hX q L 1).trans
    ((pow_zero δ).symm.le.trans (raise hu (Nat.zero_le _))))
    (large hx ht hδ hu hm (Nat.le_succ n) hn)

/-- Arbitrary prescribed integral powers use the same power of the
discarded order in the *symmetric* log moment. -/
theorem quotient_power (hX : ∀ x, |X x| ≤ 1) (q : Law Ω) (L : Ω → ℝ)
    (n : ℕ) {p : ℕ} (hp : 0 < p) :
    |actual q L X 1 - WordJet.read n (response q L X)|^p ≤
      ratioCost n ^ p * moment q L ((n+1)*p) :=
  at_moment q L (Nat.succ_pos n) hp fun _ hδ h =>
    quotient hX hδ h (Nat.le_mul_of_pos_right _ hp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Taylor
