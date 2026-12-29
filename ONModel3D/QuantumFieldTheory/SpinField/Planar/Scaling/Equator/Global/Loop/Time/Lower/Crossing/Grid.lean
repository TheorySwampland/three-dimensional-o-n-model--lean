module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Crossing.Propagate
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Integer heat samples near a fixed positive length and the disks they resolve. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Crossing

open Set Filter Metric Real
open scoped Topology

variable {ι : Type*} {V : Filter ι} {r : ι → ℝ} {F G : ι → ℂ → ℂ}
    {U D E K : Set ℂ} {c : ℂ} {a b : ℝ}

/-- Accuracy on a positive-time lattice segment. -/
def Grid (V : Filter ι) (r : ι → ℝ) (F : ι → ℂ → ℂ) (a : ℝ) : Prop :=
  ∃ δ : ℝ, 0 < δ ∧ ∀ᶠ i in V, ∀ j : ℕ, 0 < j → (j:ℝ) ≤ a*r i →
    ‖F i (((j:ℝ)*(r i)⁻¹:ℝ):ℂ)‖ ≤ exp (-δ*r i)

theorem grid_interval {α x v : ℝ} (hv : 0 < v) (hx : 0 < α) (hα : α ≤ x)
    (hxa : x+α ≤ a) (hu : 4 ≤ α*v) :
    ∃ k n : ℕ, 0 < k ∧ (n:ℝ) ≤ α*v ∧ α*v < n+1 ∧
      (∀ j : ℕ, j ≤ n → ((k+j:ℕ):ℝ) ≤ a*v) ∧
      dist (((k:ℝ)*v⁻¹:ℝ):ℂ) (x:ℂ) ≤ α/4 ∧ α/2 ≤ v⁻¹*n ∧ v⁻¹*n ≤ α := by
  let k := ⌊x*v⌋₊
  let n := ⌊α*v⌋₊
  have hk : (k:ℝ) ≤ x*v := Nat.floor_le (mul_nonneg (hx.le.trans hα) hv.le)
  have hk' : x*v < (k:ℝ)+1 := Nat.lt_floor_add_one _
  have hn : (n:ℝ) ≤ α*v := Nat.floor_le (mul_pos hx hv).le
  have hn' : α*v < (n:ℝ)+1 := Nat.lt_floor_add_one _
  refine ⟨k,n,?_,hn,hn',?_,?_,?_,?_⟩
  · have ht : 0 < (k:ℝ) := by linarith only [hu,hk',mul_le_mul_of_nonneg_right hα hv.le]
    exact_mod_cast ht
  · intro j hj
    rw [Nat.cast_add]
    have he : (j:ℝ) ≤ n := by exact_mod_cast hj
    linarith only [hk,hn,he,mul_le_mul_of_nonneg_right hxa hv.le]
  · rw [dist_eq_norm,← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,← div_eq_mul_inv,abs_le]
    constructor
    · rw [le_sub_iff_add_le,le_div_iff₀ hv]
      linarith only [hk',hu]
    · rw [sub_le_iff_le_add,div_le_iff₀ hv]
      linarith only [hk,hu]
  · rw [mul_comm,← div_eq_mul_inv,le_div_iff₀ hv]
    linarith only [hn',hu]
  · rwa [mul_comm,← div_eq_mul_inv,div_le_iff₀ hv]

theorem grid_node (v : ℝ) (k j : ℕ) :
    (((k:ℝ)*v⁻¹:ℝ):ℂ) + ((v⁻¹:ℝ):ℂ)*(j:ℂ) = ((((k+j:ℕ):ℝ)*v⁻¹:ℝ):ℂ) := by
  push_cast
  ring

theorem grid_shift {z w : ℂ} {α : ℝ} (h : dist z c ≤ α/4)
    (hw : w ∈ ball c (α/4)) : ‖w-z‖ ≤ α/2 := by
  rw [← dist_eq_norm]
  rw [mem_ball] at hw
  linarith only [hw,h,dist_triangle w c z,dist_comm z c]

end Crossing

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
