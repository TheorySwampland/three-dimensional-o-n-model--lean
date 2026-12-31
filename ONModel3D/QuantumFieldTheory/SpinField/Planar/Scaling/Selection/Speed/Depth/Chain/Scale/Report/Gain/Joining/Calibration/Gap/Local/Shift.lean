module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local.Tile

/-! A shifted inner grid lies in the authorized cube and misses all
sites beyond the phase radius. These assertions use the closed lattice
boxes, with a strict inequality for the separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local

open Recovery.Layer.Match
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open scoped Classical

variable {m q a w : ℕ} {B r t : ℝ} {x : Site}

theorem inside (hr : 0 ≤ r) (ht : t < 1/2)
    (hx : ‖Stair.point m x‖ ≤ r) (z : Site) (hz : z ∈ box q)
    (hq : (width q:ℝ)/width m ≤ t-r) :
    x+z ∈ box m ∧ ‖Stair.point m (x+z)‖ ≤ t := by
  have hm : 0 < (width m:ℝ) := Nat.cast_pos.mpr (width_pos _)
  have h₀ : 0 ≤ t := hr.trans (sub_nonneg.mp
    ((div_nonneg (Nat.cast_nonneg _) hm.le).trans hq))
  have h₁ : ‖x+z‖ ≤ (radius m t:ℝ) := by
    have he := allowance hr ht hq
    rw [exact_radius m h₀ ht] at he
    refine (norm_add_le _ _).trans ((add_le_add
      (Critical.mem_box_norm.mp (site_radius hx)) (Critical.mem_box_norm.mp hz)).trans ?_)
    rw [← Nat.cast_add]
    exact Nat.cast_le.mpr he
  constructor
  · apply Critical.mem_box_norm.mpr
    exact h₁.trans (Nat.cast_le.mpr ((exact_radius m h₀ ht).symm.le.trans (Nat.sub_le _ _)))
  rw [Stair.norm_point,div_le_iff₀ hm]
  exact h₁.trans (Nat.floor_le (mul_nonneg h₀ hm.le))

def shift (hr : 0 ≤ r) (ht : t < 1/2)
    (hx : ‖Stair.point m x‖ ≤ r) (hq : (width q:ℝ)/width m ≤ t-r) (z : ↥(box q)) :
    ↥(box m) := ⟨x+z.val,(inside hr ht hx _ z.property hq).1⟩

theorem shift_injective (hr : 0 ≤ r) (ht : t < 1/2)
    (hx : ‖Stair.point m x‖ ≤ r) (hq : (width q:ℝ)/width m ≤ t-r) :
    Function.Injective (shift hr ht hx hq) := by
  intro z z' h
  have he : x + z.val = x + z'.val := congrArg Subtype.val h
  exact Subtype.ext (add_left_cancel he)

theorem shift_ne (h : Tile B q a w) (hr : 0 ≤ r) (ht : t < 1/2)
    (hx : ‖Stair.point m x‖ ≤ r) (hq : (width q:ℝ)/width m ≤ t-r)
    {y : ↥(box m)} (hy : B^a / (width m:ℝ) ≤ ‖Stair.point m y.val - Stair.point m x‖)
    (z : ↥(box q)) : y ≠ shift hr ht hx hq z := by
  rintro rfl
  exact (h.close m x z.property).not_ge hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Local
end
