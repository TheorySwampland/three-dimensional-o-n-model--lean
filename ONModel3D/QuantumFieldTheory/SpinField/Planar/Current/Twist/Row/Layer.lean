module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Increment

/-! Counting every radial level traversed before termination. The
cardinality gain is cubic because the shell is covered with all
translated balls whose centers lie in the corresponding band. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row

open StatisticalMechanics.Susceptibility.Average

variable {V E : Type} [Fintype V]

def band (d : V → ℕ) (t k : ℕ) : Finset V :=
  Finset.univ.filter fun z => d z ≤ k+t ∧ k ≤ d z+t

def bill (d : V → ℕ) (a : ℝ) (P : V → ℝ) : ℝ := ∑ y, weight a (d y) * P y

variable {a : ℝ} {t : ℕ} {d : V → ℕ}

theorem bill_nonneg {P : V → ℝ} (h : ∀ y, 0 ≤ P y) :
    0 ≤ bill d a P :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (weight_pos _ _).le (h _)

theorem bill_sub (d : V → ℕ) (a : ℝ) (P : V → ℝ) {N : ℕ} (hn : ∀ y, d y ≤ N) :
    bill d a P - ∑ y, P y =
      ∑ k ∈ Finset.range N, rise a k * ∑ y ∈ beyond d k, P y := by
  simp only [bill, beyond, Finset.sum_filter, Finset.mul_sum, mul_ite, mul_zero,
    ← Finset.sum_sub_distrib]
  rw [Finset.sum_comm (s := Finset.range N)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [← sub_one_mul, ← rise_sum (hn y), Finset.sum_mul]
  simp only [ite_mul, zero_mul]

theorem bill_band (ha : 0 ≤ a) (ht : a*t ≤ 1) (hs : 1 ≤ t) (d : V → ℕ)
    (N : ℕ) {Q : V → ℝ} (hQ : ∀ z, 0 ≤ Q z) :
    (∑ k ∈ Finset.range N, rise a k * ∑ z ∈ band d t k, Q z) ≤
      3 * (a*t) * Real.exp 2 * bill d a Q := by
  simp only [band, Finset.sum_filter, bill, Finset.mul_sum, mul_ite, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [← mul_assoc]
  have h := mul_le_mul_of_nonneg_right (rise_band ha ht hs (d z) N) (hQ z)
  simpa only [Finset.sum_mul, ite_mul, zero_mul] using h

variable [DecidableEq V] [Fintype E] (R : Rotor V E) {x : V} {B : V → Finset V}

theorem bill_cross (ha : 0 ≤ a) (ht : a*t ≤ 1) (hs : 1 ≤ t)
    (hd : Neighbor R d) (hx : d x = 0)
    (hc : ∀ y, (t:ℝ)^3 ≤ ((Finset.univ.filter fun z => y ∈ B z).card : ℝ))
    (hb : ∀ z y, y ∈ B z → d z ≤ d y+t ∧ d y ≤ d z+t) :
    (t:ℝ)^3 * (bill d a (fun y => endpoint R x y 1) - R.M x 1) ≤
      3 * (a*t) * Real.exp 2 * bill d a (fun z => hit R (B z) x) := by
  let N := Finset.univ.sup d
  have hn (y : V) : d y ≤ N := Finset.le_sup (f := d) (Finset.mem_univ y)
  rw [← total R zero_le_one, bill_sub d a _ hn, Finset.mul_sum]
  refine le_trans ?_ (bill_band ha ht hs d N (fun z => hit_nonneg R (B z) x))
  refine Finset.sum_le_sum fun k _ => ?_
  rw [mul_left_comm]
  refine mul_le_mul_of_nonneg_left ?_ (rise_nonneg ha k)
  refine (mul_le_mul_of_nonneg_left (cross R hd (hx.le.trans (Nat.zero_le k))) (by positivity)).trans
    (hit_cover R (by positivity) ?_ x)
  intro y hy
  have he := (Finset.mem_filter.mp hy).2
  refine (hc y).trans (Nat.cast_le.mpr (Finset.card_le_card fun z hz => ?_))
  have hu := (Finset.mem_filter.mp hz).2
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,he ▸ hb z y hu⟩,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row
end
