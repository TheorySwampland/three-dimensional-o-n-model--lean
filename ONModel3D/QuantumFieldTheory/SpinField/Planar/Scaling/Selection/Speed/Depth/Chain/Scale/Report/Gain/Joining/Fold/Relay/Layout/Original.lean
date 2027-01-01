module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Position
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Layout.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Identify.Lattice
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The exact physical mesh at each integer wall has the inverse
spacing needed by the same rounded template. Its error is controlled
by the height of the original sensor, uniformly in the level. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Plan

open Critical Reference
open Network.Eliminate (sampleMesh sampleMesh_val)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos center)
open QFTInfra.Foundation (Point radius)

variable {m N j B n L i : ℕ} {p : Site} {R ρ τ b r : Spacing}
    (h : Plan m N j B n p R ρ τ b r) (hi : i ≤ n) (hL : (B:ℝ)^n ≤ R.val*width L)

local notation "v" => level b r i
local notation "a" => sampleMesh R (wall L B R r i)

include h hi hL

theorem mesh_error :
    (a).val⁻¹ ≤ width L*(v).val ∧ width L*(v).val ≤ (a).val⁻¹ + width L := by
  rw [sampleMesh_val R (h.wall_pos L hi),inv_div]
  constructor
  · rw [div_le_iff₀ R.property]
    exact (wall_le h.ratio L R r i).trans_eq (by ring)
  rw [← sub_le_iff_le_add,le_div_iff₀ R.property,wall,Nat.cast_mul,Nat.cast_pow]
  have hb : 1 ≤ (B:ℝ) := by rw [← h.ratio]; linarith only [h.large]
  have hg := (pow_le_pow_right₀ hb hi).trans hL
  have hw := mul_le_mul_of_nonneg_left
    (Nat.lt_floor_add_one ((width L:ℝ)*(R.val*r.val))).le (pow_nonneg (Nat.cast_nonneg (α := ℝ) B) i)
  simp only [level,h.ratio]
  linarith only [hw,hg]

theorem site_error {x : Point 2} (hx : radius x ≤ 4) :
    dist (center 0 L (point p v x)) (center 0 L p + Collision.cell a x) ≤ 10*width L := by
  obtain ⟨hu,hl⟩ := h.mesh_error hi hL
  exact offset p hx (abs_le.mpr ⟨by linarith only [hu,Nat.cast_nonneg (α := ℝ) (width L)],
    by linarith only [hl]⟩)

theorem unit_error (x : Point 2) (k : Fin 2) :
    |(Identify.leg_mesh a τ).val⁻¹ / width L - ((mark p τ v x k).2.1:ℝ)| ≤ 2 := by
  obtain ⟨hu,hl⟩ := h.mesh_error hi hL
  have hw := Nat.cast_pos (α := ℝ) |>.mpr (width_pos L)
  have he : (Identify.leg_mesh a τ).val⁻¹ / width L = τ.val * ((a).val⁻¹ / width L) := by
    change (τ.val⁻¹ * (a).val)⁻¹ / _ = _
    rw [mul_inv,inv_inv,mul_div_assoc]
  have h₁ : (a).val⁻¹ / width L ≤ (v).val := (div_le_iff₀ hw).mpr (hu.trans_eq (mul_comm ..))
  have h₂ : (v).val-1 ≤ (a).val⁻¹ / width L :=
    (le_div_iff₀ hw).mpr (by linarith only [hl])
  rw [he]
  change |τ.val * ((a).val⁻¹ / width L) - (height τ v:ℝ)| ≤ 2
  apply abs_le.mpr
  constructor
  · linarith only [mul_le_mul_of_nonneg_left h₂ τ.property.le,(h.zone i hi).short,height_le τ v]
  · linarith only [mul_le_mul_of_nonneg_left h₁ τ.property.le,le_height τ v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Layout.Plan
