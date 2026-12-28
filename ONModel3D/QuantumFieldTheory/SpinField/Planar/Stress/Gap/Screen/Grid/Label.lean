module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Unity
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Grid.Anchor

/-! # Support, size and buffer of the coefficients of the real current -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen

open Construction Construction.WallGate StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.LayerBridge NonGaussian MeasureTheory Filter
open scoped Topology

namespace Grid

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff box_card)
open Critical (mem_box_norm)

variable {x y i j : Site} {r L R : ℕ} {S : Finset Site}

def step (a : Fin 3) : Site := Pi.single a 1

def nodes (R r : ℕ) := box (6 * R / r + 1)

def label (R L r : ℕ) (S : Finset Site) (j : Site) := mark R L S (center r j)

def delta (R L r : ℕ) (S : Finset Site) (a : Fin 3) (j : Site) :=
  label R L r S j - label R L r S (j - step a)

theorem step_dist (r : ℕ) (j : Site) (a : Fin 3) :
    dist (center r j) (center r (j - step a)) = r := by
  rw [dist_center, dist_eq_norm, sub_sub_cancel, step, Pi.norm_single]
  simp

theorem node_mem (hr : 0 < r) (h : ‖center r j‖ ≤ 6 * (R:ℝ)) : j ∈ nodes R r := by
  rw [norm_center] at h
  rw [nodes, mem_box_norm]
  have hh : 6 * (R:ℝ) < r * (↑(6 * R / r + 1 : ℕ) : ℝ) := by
    exact_mod_cast Nat.lt_mul_div_succ (6 * R) hr
  exact le_of_lt ((mul_lt_mul_iff_right₀ (Nat.cast_pos.mpr hr)).mp (h.trans_lt hh))

theorem label_out (h : Scale r L R) (S : Finset Site) (hj : j ∉ nodes R r) :
    label R L r S j = 1 := by
  have hh : 6 * (R:ℝ) < ‖center r j‖ := lt_of_not_ge fun he => hj (node_mem h.pos he)
  have hr : 64 * (L:ℝ) ≤ R := by exact_mod_cast h.large
  exact mark_out h.radius (by linarith)

theorem Scale.le (h : Scale r L R) : (r : ℝ) ≤ L := by
  have := h.small
  exact_mod_cast (show r ≤ L by omega)

theorem Scale.real (h : Scale r L R) : 64 * (L:ℝ) ≤ R := by exact_mod_cast h.large

variable {a : Fin 3}

theorem delta_le (h : Scale r L R) (S : Finset Site) (a : Fin 3) (j : Site) :
    |delta R L r S a j| ≤ 25 * L / (R:ℝ) :=
  mark_diff S R ((step_dist r j a).trans_le h.le)

theorem delta_center (h : Scale r L R) (hd : delta R L r S a j ≠ 0) :
    3 * R - 13 * (L:ℝ) < ‖center r j‖ ∧ ‖center r j‖ < 4 * R + 13 * (L:ℝ) := by
  have he := (abs_norm_sub_norm_le (center r j) (center r (j - step a))).trans
    ((dist_eq_norm _ _).symm.trans_le ((step_dist r j a).trans_le h.le))
  obtain ⟨h₁,h₂⟩ := abs_le.mp he
  have hp := Nat.cast_nonneg (α := ℝ) L
  unfold delta label at hd
  constructor
  · by_contra! hn
    exact hd (by rw [mark_near (R := R) (L := L) (x := center r j) (by linarith),
      mark_near (by linarith), sub_self])
  · by_contra! hn
    exact hd (by rw [mark_out (L := L) (x := center r j) h.radius (by linarith),
      mark_out h.radius (by linarith), sub_self])

theorem delta_node (h : Scale r L R) (hd : delta R L r S a j ≠ 0) : j ∈ nodes R r :=
  node_mem h.pos (by linarith [(delta_center h hd).2, h.real, Nat.cast_nonneg (α := ℝ) L])

theorem delta_zone (h : Scale r L R) (hd : delta R L r S a j ≠ 0)
    (hx : x ∈ move (center r j) (box (8*L))) : x ∈ zone R L := by
  have hu := mem_move_box.mp hx
  rw [Nat.cast_mul, Nat.cast_ofNat, dist_eq_norm] at hu
  obtain ⟨hx₁,hx₂⟩ := abs_le.mp ((abs_norm_sub_norm_le _ _).trans hu)
  obtain ⟨h₁,h₂⟩ := delta_center h hd
  rw [zone_norm]
  constructor <;> linarith [h.real, Nat.cast_nonneg (α := ℝ) L]

theorem zone_middle (hx : x ∈ zone R L) : x ∈ Pressure.middle R := by
  obtain ⟨hx₁, hx₂⟩ := zone_norm.mp hx
  rw [middle_norm]
  constructor <;> linarith [Nat.cast_nonneg (α := ℝ) L, Nat.cast_nonneg (α := ℝ) R]

theorem delta_off (h : Scale r L R) (hS : S ∈ states R L)
    (hd : delta R L r S a j ≠ 0) (hx : x ∈ move (center r j) (box (8*L))) :
    ¬ active L S x := by
  rintro ⟨i, hi, he⟩
  have hx₁ := mem_move_box.mp hx
  rw [Nat.cast_mul, Nat.cast_ofNat, dist_comm] at hx₁
  have hx₂ := mem_move_box.mp he
  have h₁ := dist_triangle (center r j) x (center L i)
  have h₂ := dist_triangle (center r (j-step a)) (center r j) (center L i)
  rw [dist_comm (center r (j-step a)) (center r j), step_dist] at h₂
  have hl := Nat.cast_nonneg (α := ℝ) L
  apply hd
  rw [delta, label, label, mark, mark, anchor_eq h.block hS hi
    (by linarith : dist (center r j) (center L i) ≤ 12 * (L:ℝ)),
    anchor_eq h.block hS hi (by linarith [h.le]), sub_self]

end Grid

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen
end
