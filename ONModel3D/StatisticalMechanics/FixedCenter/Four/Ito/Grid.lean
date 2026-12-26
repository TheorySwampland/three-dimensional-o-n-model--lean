module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito.Regular
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Mesh.Basic
import Mathlib.Tactic

/-! Time slices and the exact endpoint correction of a reverse increment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito

open Mesh Finset Filter
open scoped Topology

variable {b : ℝ} {n : ℕ} {j : Fin (2*n)}

theorem size_pos (hb : 0 < b) (hn : 0 < n) : 0 < size b n := by
  unfold size
  positivity

theorem size_tendsto (b : ℝ) : Tendsto (size b) atTop (𝓝 0) :=
  tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.const_mul_atTop two_pos)

theorem mul_size (b : ℝ) (hn : 0 < n) : (2 * (n : ℝ)) * size b n = b := by
  unfold size
  field_simp

theorem time_first (b : ℝ) (hn : 0 < n) : time b n n = b / 2 := by
  unfold time
  linarith [mul_size b hn]

theorem time_last (b : ℝ) (hn : 0 < n) : time b n (2*n) = b := by
  simpa [time] using mul_size b hn

theorem time_succ (b : ℝ) (n l : ℕ) :
    time b n (l+1) = time b n l + size b n := by
  simp [time, add_mul]

theorem time_mono (hb : 0 < b) (hn : 0 < n) : Monotone (time b n) :=
  fun _ _ he => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr he) (size_pos hb hn).le

@[simp] theorem mem_later : j ∈ later n ↔ n ≤ j.val := by simp [later]

theorem time_mem (hb : 0 < b) (hn : 0 < n) (hj : j ∈ later n) :
    time b n j.val ∈ slab b ∧ time b n (j.val+1) ∈ slab b := by
  have ht := time_mono hb hn
  have h₁ := ht (mem_later.mp hj)
  have h₂ := ht (Nat.succ_le_of_lt j.isLt)
  have h₃ := ht j.val.le_succ
  rw [time_first b hn] at h₁
  rw [time_last b hn] at h₂
  exact ⟨⟨h₁,h₃.trans h₂⟩,h₁.trans h₃,h₂⟩

theorem sum_later (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ later n, f j.val = ∑ j ∈ Finset.Ico n (2*n), f j := by
  have he : (range (2*n)).filter (fun k => n ≤ k) = Finset.Ico n (2*n) := by
    ext k
    simp [and_comm]
  rw [later, sum_filter, Fin.sum_univ_eq_sum_range (fun k => if n ≤ k then f k else 0),
    ← sum_filter, he]

theorem telescope (f : ℕ → ℝ) (n : ℕ) :
    ∑ j ∈ later n, (f (j.val+1) - f j.val) = f (2*n) - f n := by
  rw [sum_later (fun k => f (k+1) - f k)]
  exact sum_Ico_sub f (by omega)

theorem later_card (n : ℕ) : (later n).card = n := by
  have he := sum_later (fun _ => (1 : ℝ)) n
  simp only [sum_const, nsmul_eq_mul, mul_one, Nat.card_Ico] at he
  exact_mod_cast he.trans (congrArg Nat.cast (show 2*n - n = n by omega))

theorem residual_eq {ι : Type} (hb : 0 < b) (hn : 0 < n)
    (W : Sample (2*n) ι) (j : Fin (2*n)) (i : ι) :
    residual W j i = -(W j i) + size b n * (X W (j.val + 1) i / time b n (j.val + 1)) := by
  have hs := size_pos hb hn
  rw [Mesh.residual, time, X_succ, Pi.add_apply]
  push_cast
  field_simp
  ring

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Ito
end
