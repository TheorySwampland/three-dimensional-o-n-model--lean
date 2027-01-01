module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry.Projection
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! A short connected support can be registered at the parent of
any of its cells. All child centers stay close to the chosen parent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry


open Reference Finset Atlas
open scoped Classical

variable {n b : ℕ} {A : ℝ}


variable {ha : 0 ≤ A}

theorem short (hn : 0 < n) (hb : 0 < b) {t : Finset (Cell (n*b))}
    (h : (contact (n*b) A ha).Connected t) (hs : 8*t.card ≤ b)
    {x y : Cell (n*b)} (hx : x ∈ t) (hy : y ∈ t) :
    dist y.center x.center ≤ A/(8*n) := by
  have he := growth h (z := @Cell.center (n*b)) (r := A / ((n*b:ℕ):ℝ))
    (fun _ _ h => h) hx t.card
  rw [min_eq_left (Nat.le_succ _)] at he
  have hu := eq_of_subset_of_card_le (filter_subset _ _) he
  have ht := (mem_filter.mp (hu.symm.subset hy : y ∈ near t Cell.center x
    (A / ((n*b:ℕ):ℝ)) t.card)).2
  refine ht.trans ?_
  rw [Nat.cast_mul]
  have hc : 8*(t.card:ℝ) ≤ b := by exact_mod_cast hs
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left hc ha]

theorem distance (hn : 0 < n) (hb : 0 < b) (hA : 16 ≤ A)
    {t : Finset (Cell (n*b))} (h : (contact (n*b) A ha).Connected t)
    (hs : 8*t.card ≤ b) {x y : Cell (n*b)} (hx : x ∈ t) (hy : y ∈ t) :
    dist y.center (Cell.parent hb x).center ≤ A/(4*n) := by
  refine (dist_triangle _ x.center _).trans
    ((add_le_add (short hn hb h hs hx hy) (Cell.parent_dist hb x)).trans ?_)
  field_simp
  linarith

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Geometry
end
