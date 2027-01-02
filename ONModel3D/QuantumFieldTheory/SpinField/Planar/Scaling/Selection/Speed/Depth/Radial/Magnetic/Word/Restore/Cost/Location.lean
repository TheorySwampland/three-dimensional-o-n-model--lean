module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Ancestor.Integer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Split
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Locate a named ancestor in an arbitrary physical chart with the actual odd block ratio. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost

open Finset MeasureTheory Metric
open Set (Ioc)
open Chain.Scale.Report.Gain.Joining
open Shield.Lattice (axis axis_dist lattice_gap)
open QFTInfra.Foundation (Point radius)
open Network.Volume (mass omega density unitVolume unitVolume_pos dist_center)
open scoped Classical
open Network.Volume (diameter)
open Experiment (Layout)
open Shield.Frontier.Letter.Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos index index_mem)
open Stress.Fixed.Gap.Screen.Grid (mem_move_box)

variable {m ℓ l : ℕ} {b : ℕ → ℝ} {L : Layout m} {A : Finset L.Index}

open Stress.Fixed.Construction.Mesh.Root

theorem ratio (hm : 0 < m) (hb : ∀ j, 0 < b j)
    (hr : ∀ j, b (j+1) = b j * (width m:ℝ)) (j : ℕ) : 2*b j ≤ b (j+1) := by
  have h : 2 ≤ (width m:ℝ) := by exact_mod_cast (show 2 ≤ width m by unfold width; omega)
  rw [hr,mul_comm]
  exact mul_le_mul_of_nonneg_left h (hb j).le

theorem increasing (hb : ∀ j, 0 < b j) (hr : ∀ j, 2*b j ≤ b (j+1)) : Monotone b :=
  monotone_nat_of_le_succ fun j => by linarith only [hr j,hb j]

theorem chart (hr : ∀ j, b (j+1) = b j * (width m:ℝ)) (ℓ j : ℕ) :
    b 0 / width ℓ * width (Layout.radius m ℓ j) = b j := by
  rw [Layout.radius_width,Nat.cast_mul,Nat.cast_pow,← mul_assoc,
    div_mul_cancel₀ _ (Nat.cast_pos.mpr (width_pos ℓ)).ne']
  induction j with
  | zero => rw [pow_zero,mul_one]
  | succ j ih => rw [pow_succ,← mul_assoc,ih,hr]

theorem ancestor (hb : ∀ j, 0 < b j) (hr : ∀ j, b (j+1) = b j * (width m:ℝ))
    (ℓ j : ℕ) (x : L.Index) :
    dist (axis (b j) (index 0 (Layout.radius m ℓ j) (L.position ℓ x)))
      (axis (b (L.level x)) (L.slot x)) ≤ b j := by
  let e := b 0 / width ℓ
  have he : 0 < e := div_pos (hb 0) (Nat.cast_pos.mpr (width_pos _))
  have hc (i : ℕ) (y : Site) :
      axis (b i) y = axis e (Block.center 0 (Layout.radius m ℓ i) y) := by
    rw [Block.center,zero_add,Shield.Lattice.axis_mul]
    exact congrArg (fun c => axis c y) (chart hr ℓ i).symm
  rw [hc,hc (L.level x),axis_dist he,dist_comm]
  have hn := mem_move_box.mp (index_mem 0 (Layout.radius m ℓ j) (L.position ℓ x))
  refine (mul_le_mul_of_nonneg_left hn he.le).trans ?_
  refine le_trans ?_ (chart hr ℓ j).le
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr
    (show Layout.radius m ℓ j ≤ width (Layout.radius m ℓ j) by unfold width; omega)) he.le

theorem named (hb : ∀ j, 0 < b j) (hr : ∀ j, b (j+1) = b j * (width m:ℝ))
    {w : ℕ × Site} (hw : w ∈ names L ℓ l A) :
    ∃ x ∈ A, L.level x ≤ w.1 ∧ w.1 ≤ l ∧
      dist (axis (b w.1) w.2) (axis (b (L.level x)) (L.slot x)) ≤ b w.1 := by
  obtain ⟨x,hx,h⟩ := mem_biUnion.mp hw
  obtain ⟨j,hj,rfl⟩ := mem_image.mp h
  exact ⟨x,hx,(mem_Icc.mp hj).1,(mem_Icc.mp hj).2,ancestor hb hr ℓ j x⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Cost
end
