module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Cell
import Mathlib.Tactic.Linarith

/-! Locate a child by its distance from the distinguished one. The
last usable bin leaves a fixed margin before the parent boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap

open Network.Flow
open Letter.Period.Magnetic.Report (tile mesh_pos tile_zero)
open Stress.Fixed.Construction.Mesh.Root.Block (width)

variable {κ : Type} {F : Frame κ} {m M N : ℕ} {u x : ℝ}

structure Bands (F : Frame κ) (m M N : ℕ) (u : ℝ) where
  base : 1 < F.ratio.val
  terminal : M < N
  width_eq : (width m:ℝ) = F.ratio.val^N
  fraction : ℝ
  pos : 0 < fraction
  small : fraction ≤ 1
  inner : 1+u ≤ fraction * (F.ratio.val*u)

namespace Bands

variable (b : Bands F m M N u)

include b in
theorem mono {i j : ℕ} (h : i ≤ j) : (tile F m i).val ≤ (tile F m j).val :=
  div_le_div_of_nonneg_right (pow_le_pow_right₀ b.base.le h) (mesh_pos m).le

include b in
theorem full : (tile F m N).val = 1 := by
  change F.ratio.val^N / (width m:ℝ) = 1
  rw [← b.width_eq,div_self (mesh_pos m).ne']

theorem bracket (x : ℝ) : ∃ n : ℕ,
    F.ratio.val^n ≤ max 1 (b.fraction*x*width m) ∧
    max 1 (b.fraction*x*width m) < F.ratio.val^(n+1) :=
  exists_nat_pow_near (le_max_left _ _) b.base

def index (x : ℝ) := min M (b.bracket x).choose

theorem cap (x : ℝ) : b.index x ≤ M := min_le_left _ _

theorem below {a : ℕ} (ha : a ≤ b.index x) (hn : a ≠ 0) :
    (tile F m a).val ≤ b.fraction*x := by
  have hh := (pow_le_pow_right₀ b.base.le (ha.trans (min_le_right _ _))).trans
    (b.bracket x).choose_spec.1
  exact (div_le_iff₀ (mesh_pos m)).mpr ((le_max_iff.mp hh).resolve_left
    (one_lt_pow₀ b.base hn).not_ge)

theorem outer {a : ℕ} (ha : a ≤ b.index x) (hx : (tile F m 0).val ≤ x) :
    (tile F m a).val ≤ x := by
  by_cases hz : a = 0
  · rwa [hz]
  exact (b.below ha hz).trans (mul_le_of_le_one_left ((tile F _ _).property.le.trans hx) b.small)

theorem inside {c : ℕ} (hc : c ≤ M) (hi : b.index x + 2 ≤ c)
    (hx : 0 ≤ x) (hu : 0 ≤ u) :
    x + x*u ≤ (tile F m c).val*u := by
  let n := (b.bracket x).choose
  have he : b.index x = n := min_eq_right (by
    change min M n + 2 ≤ c at hi
    omega)
  rw [he] at hi
  have ht : b.fraction*x ≤ (tile F m (n+1)).val :=
    (le_div_iff₀ (mesh_pos m)).mpr ((le_max_right _ _).trans (b.bracket x).choose_spec.2.le)
  have hw : (tile F m (n+2)).val = (tile F m (n+1)).val * F.ratio.val := by
    change F.ratio.val^(n+1+1) / _ = F.ratio.val^(n+1) / _ * _
    rw [pow_succ _ (n+1),div_mul_eq_mul_div]
  calc
    _ = x*(1+u) := by ring
    _ ≤ x*(b.fraction*(F.ratio.val*u)) := mul_le_mul_of_nonneg_left b.inner hx
    _ = b.fraction*x*(F.ratio.val*u) := by ring
    _ ≤ (tile F m (n+1)).val*(F.ratio.val*u) :=
      mul_le_mul_of_nonneg_right ht (mul_nonneg F.ratio.property.le hu)
    _ = (tile F m (n+2)).val*u := by rw [hw,mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_right (b.mono hi) hu

end Bands
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap
end
