module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Tile.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Retain quantitative lower and upper separations on the union of the continuous and discrete regions. A displacement to either side of a boundary can use the same bounds. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile

open MeasureTheory Filter Set
open QFTInfra.Foundation (Point)
open Letter.Period.Magnetic.Recovery.Local.Grid (tile point mem_tile)
open Stress.Fixed.Construction.Mesh.Root (embed nearest)
open scoped Topology Classical symmDiff

variable {S : Finset Site} {a v R r δ : ℝ} {x y z : Point 2} {i j : Site}

variable {L U Y : ℝ}

structure Bounds (a L U : ℝ) (x y : Point 2) (c i : Site) : Prop where
  physical : ‖x-y‖ ∈ Icc L U
  lattice : a*‖c-i‖ ∈ Icc L U

theorem enclosure (ha : 0 < a) (hx : x ∈ piece a z i)
    (h : ‖x-z‖ ≤ R ∨ ‖i‖ ≤ a⁻¹*R) :
    ‖x-z‖ ≤ R+a ∧ a*‖i‖ ≤ R+a := by
  have hb := Letter.Period.Magnetic.Recovery.Local.Grid.distance ha
    (show x-z ∈ tile a i from hx)
  have hh := (abs_norm_sub_norm_le _ _).trans hb
  rw [point,norm_smul_of_nonneg ha.le,Stress.Fixed.Construction.Mesh.Height.embed_norm,abs_le] at hh
  rw [le_inv_mul_iff₀ ha] at h
  rcases h with h | h <;> constructor <;> linarith only [ha,h,hh]

theorem separated {d : ℕ} (ha : 0 < a) (hδ : δ ∈ Icc (0:ℝ) 1)
    (hx : x ∈ piece a z i) (hy : dist (point a j) (y-z) ≤ a)
    (hr : |a*d-r| ≤ a) (hz : ‖x-z‖ ≤ R+a) (hY : ‖y-z‖ ≤ Y)
    (hL : L+3*a ≤ r*δ) (hU : R+Y+3*a ≤ U)
    (h : r*δ < ‖x-y‖ ∨ d*δ < ‖i-j‖) :
    Bounds a L U x y i j := by
  have h₁ := abs_le.mp (discrepancy ha hx hy)
  have h₂ := mul_le_mul_of_nonneg_right (abs_le.mp hr).1 hδ.1
  have h₃ := mul_le_of_le_one_right ha.le hδ.2
  rw [norm_sub_rev y] at hY
  have h₄ := (norm_sub_le_norm_sub_add_norm_sub x z y).trans (add_le_add hz hY)
  have h₅ : L+2*a ≤ ‖x-y‖ ∨ L+2*a ≤ a*‖i-j‖ := by
    rcases h with h|h
    · exact Or.inl (by linarith only [h,hL,ha])
    exact Or.inr (by linarith only [hL,h₂,h₃,mul_lt_mul_of_pos_left h ha])
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · rcases h₅ with h|h <;> linarith only [h,h₁,ha]
  · linarith only [h₄,hU,ha]
  · rcases h₅ with h|h <;> linarith only [h,h₁,ha]
  · linarith only [h₄,hU,h₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Tile
end
