module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Leg
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout.Replace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Each thick sensor lies strictly within the wall of its own chosen
aperture, independently of the parameter used to round the diagram. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout

open Critical Reference Finset
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width center region tile)
open Recovery.Layer.Band.Tree (combine extent width_extent)
open Selection.Return.Local.Digit.Hole (ancestor residue residue_mem radius_extent)
open Survey (thickness ring stop)
open scoped Classical

variable {A : Type} [Fintype A] {m j d L : ℕ} {K : Channel (width m) A} {p x : Site}

open Network
open Network.Diagram (Shape Data Chain Branch Node)
open Magnetic.Word.Geometry (scene loc unit scale Allowed)
open QFTInfra.Foundation (Point radius)
open Stress (position)
open Filter
open scoped Topology

variable {κ : Type} {F : Flow.Frame κ} {t : F.Tone} {R : Spacing}
    {i : Chain (Contact.form t)} {k B N : ℕ} {T : ℝ}

open Network.Flow.Mark (Book)
variable {a : Signal.Mark} {g : ℕ} {ρ : Spacing} {b : Book κ}
    {u : Cut.Atom (Contact.form t)}

open Magnetic.Word.Geometry (Accurate)

theorem point_distance (b : Book κ) (j : ℕ) (hu : Allowed u)
    (he : (spacing T).val * width L = (Signal.step F j).val) :
    ((point b t j u).2.1:ℝ) * width L ≤
    Short.size b.unit F.ratio.val (scene t) u * Real.exp T := by
  rw [point_size b j hu,← he]
  have hv : 0 < Short.size b.unit F.ratio.val (scene t) u := by
    rw [← Short.size_eq b.unit F.ratio.property]
    exact (Cut.label b.unit F.ratio.val F.ratio.property (scene t) u).2.1.property
  rw [← le_div_iff₀ (Nat.cast_pos.mpr (Block.width_pos L))]
  refine (Nat.floor_le (div_nonneg hv.le (mul_nonneg (spacing T).property.le
    (Nat.cast_nonneg _)))).trans ?_
  rw [div_mul_eq_div_div,show (spacing T).val = (Real.exp T)⁻¹ from Real.exp_neg T,div_inv_eq_mul]

theorem satellite_le (ρ : Spacing) (b : Book κ) (j : ℕ) (hu : Allowed u)
    (he : (spacing T).val * width L = (Signal.step F j).val) :
    width L * diameter ρ (point b t j u) ≤
    Wall.radius ρ T (Short.size b.unit F.ratio.val (scene t) u) := by
  refine Nat.le_floor ?_
  rw [Nat.cast_mul]
  refine (mul_le_mul_of_nonneg_left (diameter_le ..) (Nat.cast_nonneg _)).trans ?_
  rw [mul_left_comm,mul_comm (width L:ℝ)]
  exact mul_le_mul_of_nonneg_left (point_distance b j hu he) ρ.property.le

theorem satellite {δ : ℝ} (hF : F.ratio.val = (B : ℝ))
    (he : (spacing T).val * width L = (Signal.step F j).val)
    (hu : Allowed u) (hc : Accurate R T δ B (scene t) u)
    (ht : δ * unit B (scene t) u ≤ (Signal.step F j).val) (ρ : Spacing) (b : Book κ) :
    Aligned L (diameter ρ (point b t j u))
      (Wall.radius ρ T (Short.size b.unit F.ratio.val (scene t) u))
      (point b t j u).1 (siteAt R T B t u) := by
  refine ⟨?_,Nat.mul_le_mul (by decide : 3 ≤ 4) (satellite_le ρ b j hu he)⟩
  rw [dist_comm,dist_eq_norm,point,Short.mark_eq _ _ _ _ hu]
  have hh := Target.offset_bound he hc ht
  rw [← hF] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Layout
end
