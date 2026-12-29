module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Backward
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Balance

/-! Translate both rows by the same tangential vector before
taking their pairing. The midplane observation is carried along
by the translation as well. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex

open Critical MeasureTheory Filter Stress
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config)
open Stress.Shear.Net.Window (Atom placed reflected radial)
open scoped Topology RealInnerProductSpace

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)

open QFTInfra.Foundation (radius)
open Stress.Insertion.Radial (Lowest Eigen)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Reference Meet.Reading
open LocalTest (regular)
open Low (Observation Setup)
open Meet.Restart.Layer (slice_summable slice_hasSum)
local notation "G" => magneticExtension (normalizedKernel Q)
variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {m : ℕ} {v : Model Q Δ m A} (h : Joint Q) {z : space Q Δ}

open Stress.Fixed.Construction.Mesh.Root (embed)
open Annulus.Symmetry.Physical.Translation (shift)
open Annulus (move move_preserving move_add)
open Recovery.Strong.Magnetic (info)

def stationary (Y : Tangent → Radial.Ambient Q) : Prop :=
  ∀ x, Y x = shift s (embed (site 0 x)) (Y 0)

theorem relative (z : space Q Δ) (t : ℕ) {Y : Tangent → Radial.Ambient Q}
    (hy : stationary s Y) (x y : Tangent) :
    ⟪Y x,face s h z t y⟫ = ⟪Y (x-y),face s h z t 0⟫ := by
  have he (x y : Tangent) :
      ⟪Y x,face s h z t y⟫ = ⟪Y 0,insertion s h z (spot t 0 (x-y)) unit⟫ := by
    have hxy : spot t 0 (x-y) + embed (site 0 x) = peak t + embed (site 0 y) := by
      have hd := displacement 0 0 x y
      rw [sub_zero] at hd
      rw [spot,hd]
      abel
    rw [hy x]
    conv_rhs => rw [← (shift s (embed (site 0 x))).inner_map_map]
    rw [shift_insertion,hxy]
    rfl
  rw [he,he (x-y) 0,sub_zero]

theorem scan (v : Model Q Δ m A) (z : space Q Δ) (t : ℕ)
    (T : Hilbert v.q →L[ℝ] Radial.Ambient Q) (F : Tangent → regular v.fixed)
    (hf : stationary v.system (fun y => T (F y).val))
    (hs : Summable fun y => ⟪T (F y).val,face v.system h z t 0⟫) :
    Tendsto (fun M => ⟪T (row M F).val,row M (face v.system h z t)⟫)
      atTop (𝓝 (∑' y, ⟪T (F y).val,face v.system h z t 0⟫)) := by
  refine (area (F := fun y => T (F y).val) («G» := face v.system h z t)
    hs (relative v.system h z t hf)).congr fun M => ?_
  simp only [row,Submodule.coe_smul_of_tower,Submodule.coe_sum,map_smul,map_sum]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
