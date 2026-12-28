module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Square
public import Mathlib.Algebra.BigOperators.Field

/-! # Binary averages preserving the mixed difference identities -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

open Finset

def dx (n : ℕ) : Node := (2^n,0)
def dy (n : ℕ) : Node := (0,2^n)

theorem dx_succ (n : ℕ) : dx (n+1) = dx n + dx n := by
  simp [dx, pow_succ, mul_two]

theorem dy_succ (n : ℕ) : dy (n+1) = dy n + dy n := by
  simp [dy, pow_succ, mul_two]

def diff (d : Node) (f : Field) (z : Node) : ℝ := f (z+d) - f z
def mix (d : Node) (f : Field) (z : Node) : ℝ := (f z + f (z+d)) / 2

/-- Two binary averages along each of the two directions. -/
def blend (d e : Node) (f : Field) : Field :=
  mix d (mix d (mix e (mix e f)))

/-- Three averages along the first direction and one along the second. -/
def along (d e : Node) (f : Field) : Field :=
  mix d (mix d (mix d (mix e f)))

theorem diff_comm (d e : Node) (f : Field) : diff d (diff e f) = diff e (diff d f) := by
  funext z
  simp only [diff, add_assoc, add_comm d e]
  ring

theorem mix_comm (d e : Node) (f : Field) : mix d (mix e f) = mix e (mix d f) := by
  funext z
  simp only [mix, add_assoc, add_comm d e]
  ring

theorem diff_mix (d e : Node) (f : Field) : diff d (mix e f) = mix e (diff d f) := by
  funext z
  simp only [diff, mix, add_assoc, add_comm d e]
  ring

theorem blend_comm (d e : Node) (f : Field) : blend d e f = blend e d f := by
  simp only [blend, mix_comm d e]

theorem mix_preserves {d e : Node} {m a : Field} (h : diff d m = diff e a) (u : Node) :
    diff d (mix u m) = diff e (mix u a) := by
  rw [diff_mix, h, diff_mix]

theorem double_preserves {d e : Node} {m a : Field} (h : diff d m = diff e a) :
    diff (d+d) (mix e m) = diff (e+e) (mix d a) := by
  funext z
  have hs := congrFun (mix_preserves (mix_preserves h d) e) z
  simp only [diff, mix, add_assoc, add_comm d e, add_left_comm d e] at hs ⊢
  linarith only [hs]

theorem blend_preserves {d e : Node} {m a : Field} (h : diff d m = diff e a) :
    diff (d+d) (blend d e m) = diff (e+e) (along d e a) := by
  have hs := mix_preserves (mix_preserves (mix_preserves (double_preserves h) e) d) d
  unfold blend along
  rw [mix_comm d e a]
  exact hs

theorem mix_mono {f g : Field} (h : ∀ w, f w ≤ g w) (d z : Node) :
    mix d f z ≤ mix d g z := by
  unfold mix
  exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) (by norm_num)

theorem mix_nonneg {f : Field} (h : ∀ w, 0 ≤ f w) (d z : Node) : 0 ≤ mix d f z :=
  div_nonneg (add_nonneg (h _) (h _)) (by norm_num)

theorem blend_nonneg {f : Field} (h : ∀ w, 0 ≤ f w) (d e z : Node) :
    0 ≤ blend d e f z :=
  mix_nonneg (mix_nonneg (mix_nonneg (mix_nonneg h e) e) d) d z

theorem sum_mix_le (f : Field) (hf : ∀ w, 0 ≤ f w) (z d : Node)
    {m l : ℕ} (hx : m + d.1 ≤ l) (hy : m + d.2 ≤ l) :
    ∑ w ∈ square z m, mix d f w ≤ ∑ w ∈ square z l, f w := by
  unfold mix
  rw [← sum_div, sum_add_distrib]
  have h₀ := sum_le_sum_of_subset_of_nonneg (square_mono z (show m ≤ l by omega))
    (f := f) (fun w _ _ => hf w)
  linarith only [h₀, sum_shift_le f hf z d hx hy]

theorem sum_blend_le (f : Field) (hf : ∀ w, 0 ≤ f w) (z : Node) (n : ℕ)
    {m l : ℕ} (hl : m + 4 * 2^n ≤ l) :
    ∑ w ∈ square z m, blend (dx n) (dy n) f w ≤ ∑ w ∈ square z l, f w := by
  have h₁ := mix_nonneg hf (dy n)
  have h₂ := mix_nonneg h₁ (dy n)
  have h₃ := mix_nonneg h₂ (dx n)
  exact (sum_mix_le _ h₃ z (dx n) (l := m+2^n) (by simp [dx]) (by simp [dx])).trans
    ((sum_mix_le _ h₂ z (dx n) (l := m+2*2^n) (by simp only [dx]; omega) (by simp only [dx]; omega)).trans
    ((sum_mix_le _ h₁ z (dy n) (l := m+3*2^n) (by simp only [dy]; omega) (by simp only [dy]; omega)).trans
      (sum_mix_le _ hf z (dy n) (by simp only [dy]; omega) (by simp only [dy]; omega))))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
