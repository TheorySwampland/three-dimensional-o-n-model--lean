module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Unit
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Place a leaf test in the terminal half-cell. Its original
reading and its reading in the terminal field differ by precisely
the measured magnetic multiplier. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart

open MeasureTheory Critical NonGaussian Scaling QFTInfra.Foundation Layer.Match
open Layer.Band.Tree (combine)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Multiple.Expansion.Window (placeTest placeTest_apply)
local notation "Ω" => SpinConfiguration 2

def wide (r : ℕ) : Spacing := ⟨width r,Nat.cast_pos.mpr (width_pos r)⟩

def tile (Δ : ℝ) (r : ℕ) (d : ↥(box r)) (f : RealTest) :=
  placeTest Δ (Bump.mesh r) ((Bump.mesh r).val • embed d.val) f

variable {S : LatticeFamily} {ν : ProbabilityMeasure Ω} {f : RealTest}

theorem tile_apply (Δ : ℝ) (r : ℕ) (d : ↥(box r)) (f : RealTest) (x : Point 2) :
    tile Δ r d f x = (width r:ℝ)^3 / (width r:ℝ)^Δ *
      f ((width r:ℝ) • x - embed d.val) := by
  have hp : 0 < (width r:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [tile,placeTest_apply]
  change ((width r:ℝ)⁻¹) ^ (Δ-3) *
    f (((width r:ℝ)⁻¹)⁻¹ • (x - (width r:ℝ)⁻¹ • embed d.val)) = _
  rw [inv_inv,smul_sub,smul_inv_smul₀ hp.ne',Real.inv_rpow hp.le,Real.rpow_sub hp,inv_div,
    show (3:ℝ) = ↑(3:ℕ) by norm_num,Real.rpow_natCast]

theorem tile_interior (Δ : ℝ) (r : ℕ) (d : ↥(box r)) (hf : Stair.Interior f) :
    Stair.Interior (tile Δ r d f) := by
  intro x hx
  have h : 1/2 < ‖(width r:ℝ) • x - embed d.val‖ := by
    have hh := norm_le_norm_sub_add ((width r:ℝ) • x) (embed d.val)
    rw [norm_smul,Real.norm_of_nonneg (Nat.cast_nonneg _),embed_norm] at hh
    have hq := mul_lt_mul_of_pos_left hx (Nat.cast_pos.mpr (width_pos r) : 0 < (width r:ℝ))
    have hw : (width r:ℝ) = 2*(r:ℝ)+1 := by simp [width]
    linarith only [hh,hq,hw,mem_box_norm.mp d.property]
  rw [tile_apply,hf _ h,mul_zero]

theorem compact (hf : Stair.Interior f) : HasCompactSupport ⇑f := by
  refine HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall 0 (1/2)) ?_
  intro x hx
  rw [Metric.mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (hf x h)

theorem mesh (r L : ℕ) :
    Dilation.mesh (wide r) (Bump.mesh (combine r L)) = Bump.mesh L := by
  have hp : 0 < (width r:ℝ) := Nat.cast_pos.mpr (width_pos _)
  rw [Letter.Unit.mesh_combine]
  apply Subtype.ext
  change (width r:ℝ) * ((width r:ℝ)⁻¹ * (width L:ℝ)⁻¹) = _
  rw [← mul_assoc,mul_inv_cancel₀ hp.ne',one_mul]
  rfl

theorem placed (Δ : ℝ) (r : ℕ) (d : ↥(box r)) (f : RealTest) (j : Fin 2) :
    componentTest (N := 2) j (tile Δ r d f) =
      ((width r:ℝ)^3 / (width r:ℝ)^Δ) •
        Dilation.pull (wide r) (Bump.translate d.val (componentTest (N := 2) j f)) := by
  apply SchwartzMap.ext
  intro x
  change componentTest (N := 2) j (tile Δ r d f) x = ((width r:ℝ)^3 / (width r:ℝ)^Δ) •
    componentTest (N := 2) j f ((width r:ℝ) • x - embed d.val)
  rw [componentTest_apply (N := 2) j,componentTest_apply (N := 2) j,tile_apply,mul_smul]

theorem tile_sample (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (L : ℕ) (σ : Ω) (Δ : ℝ) (r : ℕ) (d : ↥(box r)) (f : RealTest) (j : Fin 2) :
    Bump.scale ν L * S (Bump.mesh L) σ (Bump.translate d.val (componentTest (N := 2) j f)) =
      Stair.multiplier ν r L ((width r:ℝ)^Δ) *
        Sphere.sample ν S (combine r L) σ (componentTest j (tile Δ r d f)) := by
  have ha := Bump.scale_pos hν (combine r L)
  have hb := Real.rpow_pos_of_pos (Nat.cast_pos.mpr (width_pos r) : 0 < (width r:ℝ)) Δ
  rw [placed,Sphere.sample,smul_apply,map_smul,smul_eq_mul,smul_eq_mul,Stair.multiplier,
    ← mesh r L,Dilation.raw hS]
  change Bump.scale ν L * ((width r:ℝ)^3 * _) = _
  field_simp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Restart
end
