module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Region.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Definition
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Box.Mesh

/-! Round each chain's first radius and retain exact integer ratios along the chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice

open Critical Filter Stress
open scoped Topology

variable {s : Shape}

def origin (a : Spacing) (x : Data s) (i : Branch s) : Site :=
  Collision.cell a (center x (first i))

def extra : Branch s → ℕ
  | .inl _ => 0
  | .inr i => s.2.2 i

def start (B : ℕ) (a : Spacing) (x : Data s) (i : Branch s) : ℕ :=
  ⌊size (B : ℝ) x (first i) * a.val⁻¹⌋₊

def stop (B : ℕ) (a : Spacing) (x : Data s) (i : Branch s) : ℕ :=
  B ^ extra i * start B a x i

theorem size_last (B : ℝ) (x : Data s) (i : Branch s) :
    size B x (last i) = B ^ extra i * size B x (first i) := by
  cases i with
  | inl i => simp [first, last, size, extra]
  | inr i =>
    change (x.2 i).2.val * B ^ (s.2.2 i) =
      B ^ (s.2.2 i) * ((x.2 i).2.val * B ^ (0 : ℕ))
    rw [pow_zero, mul_one, mul_comm]

variable {B : ℕ} {a : ℕ → Spacing} {x : Data s}

theorem origin_limit (ha : Vanishing a) (i : Branch s) :
    Tendsto (fun n => position (a n) (origin (a n) x i)) atTop (𝓝 (center x (first i))) := by
  refine tendsto_iff_dist_tendsto_zero.mpr (squeeze_zero (fun _ => dist_nonneg) ?_ ha)
  exact fun n => Collision.rounded_dist (a n) (center x (first i))

theorem start_atTop (ha : Vanishing a) (hB : 0 < B) (i : Branch s) :
    Tendsto (fun n => start B (a n) x i) atTop atTop :=
  (Fixed.Construction.floor_radius ha (positive (by exact_mod_cast hB) x (first i))).1

theorem start_limit (ha : Vanishing a) (hB : 0 < B) (i : Branch s) :
    Tendsto (fun n => (a n).val * (start B (a n) x i : ℝ)) atTop (𝓝 (size B x (first i))) :=
  (Fixed.Construction.floor_radius ha (positive (by exact_mod_cast hB) x (first i))).2

theorem stop_limit (ha : Vanishing a) (hB : 0 < B) (i : Branch s) :
    Tendsto (fun n => (a n).val * (stop B (a n) x i : ℝ)) atTop (𝓝 (size B x (last i))) := by
  rw [size_last]
  simpa only [stop, Nat.cast_mul, Nat.cast_pow, mul_left_comm ((B : ℝ) ^ extra i)] using
    (start_limit (x := x) ha hB i).const_mul ((B : ℝ) ^ extra i)

theorem eventually_positive (ha : Vanishing a) (hB : 0 < B) :
    ∀ᶠ n in atTop, ∀ i : Branch s, 0 < start B (a n) x i ∧ 0 < stop B (a n) x i := by
  refine eventually_all.mpr fun i => ?_
  filter_upwards [tendsto_atTop.mp (start_atTop (x := x) ha hB i) 1] with n hn
  exact ⟨hn, Nat.mul_pos (Nat.pow_pos hB) hn⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Diagram.Lattice
