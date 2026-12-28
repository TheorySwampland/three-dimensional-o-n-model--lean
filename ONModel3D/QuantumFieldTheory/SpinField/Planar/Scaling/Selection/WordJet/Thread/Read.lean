module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Chain
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Evaluation at the displaced point along one sparse path. Each step
discards only a triangular region of total degree greater than m.
The error accumulates additively in the number of steps. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Chain

open PowerSeries Finset

variable {R : Type*} [CommRing R] {N : RingSeminorm R} {n m : ℕ} {r : ℝ}

theorem small_full {v : Chain R} (h : v.drift N n ≤ 1/2) (h₀ : N (v.full 0) ≤ 2)
    (h₁ : v.loss N n ≤ 1) {j : ℕ} (hj : j ≤ n) :
    N (v.full j) ≤ 6 :=
  (v.bound _ _ h hj).trans (by linarith only [h₀, h₁])

theorem small_local {v : Chain R} (hN : N 1 ≤ 1) (h : v.drift N n ≤ 1/2)
    {i : ℕ} (hi : i < n) : N (v.added i) ≤ 2 ∧ N (v.near i) ≤ 2 := by
  have ha := apply_nonneg N (v.added i - 1)
  have hb := apply_nonneg N (v.near i - 1)
  have h₁ := (single_le_sum (f := fun j => N (v.added j - 1) + N (v.near j - 1))
    (fun _ _ => add_nonneg (apply_nonneg _ _) (apply_nonneg _ _)) (mem_range.mpr hi)).trans h
  exact ⟨(sub_add_bound N _ 1).trans (by linarith only [hb, h₁, hN]),
    (sub_add_bound N _ 1).trans (by linarith only [ha, h₁, hN])⟩

/-- The extracted path after translation of the original expansion. -/
def evaluated (v : Chain (PowerSeries R)) (m : ℕ) : Chain R where
  full i := read m (v.full i)
  near i := read m (v.near i)
  added i := read m (v.added i)

variable {v : Chain (PowerSeries R)} {w : Chain R}

theorem drift_evaluated (hr : 1 ≤ r) :
    (v.evaluated m).drift N n ≤ v.drift (radius N m r) n := by
  unfold drift
  refine sum_le_sum fun i _ => add_le_add ?_ ?_
  · simpa only [evaluated, read_sub, read_one] using read_le_radius N m hr (v.added i - 1)
  · simpa only [evaluated, read_sub, read_one] using read_le_radius N m hr (v.near i - 1)

theorem drift_compare (w u : Chain R) (N : RingSeminorm R) (n : ℕ) :
    w.drift N n ≤ w.localError N n u + u.drift N n := by
  rw [drift, localError, drift, ← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have h (a b : R) : N (a-1) ≤ N (a-b) + N (b-1) := by
    simpa only [sub_add_sub_cancel] using map_add_le_add N (a-b) (b-1)
  exact (add_le_add (h _ (u.added i)) (h _ (u.near i))).trans_eq (by ring)

theorem defect_evaluated (hN : N 1 ≤ 1) (hr : 1 ≤ r)
    (h : v.drift (radius N m r) n ≤ 1/2)
    (h₀ : radius N m r (v.full 0) ≤ 2) (h₁ : v.loss (radius N m r) n ≤ 1)
    {i : ℕ} (hi : i < n) :
    N ((v.evaluated m).defect i) ≤
      radius N m r (v.defect i) + 24 * (r⁻¹)^(m+1) := by
  have hc := small_local (by simpa using hN) h hi
  have ht (f g : PowerSeries R) (hf : radius N m r f ≤ 6) (hg : radius N m r g ≤ 2) :
      N (read m f * read m g - read m (f*g)) ≤ (r⁻¹)^(m+1) * (6 * 2) :=
    (read_mul_error N m hr _ _).trans (mul_le_mul_of_nonneg_left
      (mul_le_mul hf hg (apply_nonneg _ _) (by norm_num))
      (pow_nonneg (inv_nonneg.mpr (zero_le_one.trans hr)) _))
  have ha := ht _ _ (small_full h h₀ h₁ hi) hc.2
  have hb := ht _ _ (small_full h h₀ h₁ hi.le) hc.1
  have he := sub_add_bound N ((v.evaluated m).defect i) (read m (v.defect i))
  have hi' := add_le_add ((map_sub_le_add N _ _).trans (add_le_add ha hb))
    (read_le_radius N m hr (v.defect i))
  simp only [defect, evaluated, read_sub] at he hi'
  rw [sub_sub_sub_comm] at he
  exact he.trans (hi'.trans_eq (by rw [defect]; ring))

theorem loss_evaluated (hN : N 1 ≤ 1) (hr : 1 ≤ r)
    (h : v.drift (radius N m r) n ≤ 1/2)
    (h₀ : radius N m r (v.full 0) ≤ 2) (h₁ : v.loss (radius N m r) n ≤ 1) :
    (v.evaluated m).loss N n ≤
      v.loss (radius N m r) n + n * (24 * (r⁻¹)^(m+1)) := by
  refine (sum_le_sum (s := range n) fun _ hi =>
    defect_evaluated hN hr h h₀ h₁ (mem_range.mp hi)).trans_eq ?_
  rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  rfl

/-- Local table comparison and separation at both ends give the
comparison of the full prefix, in the same seminorm as the inputs. -/
theorem substitute (hN : N 1 ≤ 1) (hr : 1 ≤ r)
    (h : v.drift (radius N m r) n ≤ 1/4)
    (h₀ : radius N m r (v.full 0) ≤ 2) (h₁ : v.loss (radius N m r) n ≤ 1)
    (hc : w.localError N n (v.evaluated m) ≤ 1/4) {j : ℕ} (hj : j ≤ n) :
    N (w.full j - read m (v.full j)) ≤
      2 * (N (w.full 0 - read m (v.full 0)) +
        (w.loss N n + (v.loss (radius N m r) n + n * (24 * (r⁻¹)^(m+1))) +
          6 * w.localError N n (v.evaluated m))) := by
  have hv : v.drift (radius N m r) n ≤ 1/2 := h.trans (by norm_num)
  have hw := (w.drift_compare (v.evaluated m) N n).trans
    ((add_le_add hc ((drift_evaluated hr).trans h)).trans (by norm_num : (1:ℝ)/4 + 1/4 ≤ 1/2))
  have hb (i) (hi : i ≤ n) : N ((v.evaluated m).full i) ≤ 6 :=
    (read_le_radius N m hr _).trans (small_full hv h₀ h₁ hi)
  exact (w.compare N n (v.evaluated m) hw hb hj).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (add_le_add (add_le_add le_rfl (loss_evaluated hN hr hv h₀ h₁)) le_rfl)) (by norm_num))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Thread.Chain
