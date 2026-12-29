module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Insertion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Lift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Line
import Mathlib.Tactic.Abel

/-! The translated point probes on the positive side match the
normal and tangential site indices without changing their field
normalization. -/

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

theorem shift_insertion (z : space Q Δ) (y x : Point 2) (r : Spacing) :
    shift s y (insertion s h z x r) = insertion s h z (x+y) r := by
  rw [insertion,insertion,map_smul]
  congr 1
  let X := realize s h z
  change shift s y (place s x r X) = place s (x+y) r X
  apply Lp.ext
  have hm := move_preserving s.normalized y
  refine ((Lp.coeFn_compMeasurePreserving _ hm).trans
    (hm.quasiMeasurePreserving.ae_eq_comp
      (Lp.coeFn_compMeasurePreserving X (preserving s x r)))).trans ?_
  refine Filter.EventuallyEq.trans ?_
    (Lp.coeFn_compMeasurePreserving X (preserving s (x+y) r)).symm
  exact .of_forall fun ω => by simp only [Function.comp_apply,affine,move_add]

def face (z : space Q Δ) (t : ℕ) (y : Tangent) :=
  insertion s h z (peak t + embed (site 0 y)) unit

theorem face_upper (z : space Q Δ) {t : ℕ} (ht : 2 ≤ t) (y : Tangent) :
    AEStronglyMeasurable[info above] (face s h z t y) (normalizedLaw Q).toMeasure :=
  ((chamber_mem s ..).mp (insertion_inside s h z _ _)).mono
    (Recovery.Strong.Magnetic.info_mono (peak_above ht y))

theorem displacement (j k : ℤ) (x y : Tangent) :
    embed (site (j-k) (x-y)) = embed (site j x) - embed (site k y) := by
  rw [site_sub]
  funext i
  exact Int.cast_sub _ _

theorem face_pair (z : space Q Δ) (t : ℕ) (x y : Tangent) :
    ⟪face s h z t x,face s h z t y⟫ =
      ⟪insertion s h z (embed (site 0 (x-y))) unit,insertion s h z 0 unit⟫ := by
  let d := peak t + embed (site 0 y)
  have he : embed (site 0 (x-y)) + d = peak t + embed (site 0 x) := by
    have hd := displacement 0 0 x y
    rw [sub_zero] at hd
    unfold d
    rw [hd]
    abel
  conv_rhs => rw [← (shift s d).inner_map_map]
  rw [shift_insertion,shift_insertion,he,zero_add]
  rfl

theorem lift_site (v : Model Q Δ m A) (F : regular v.fixed) (j : ℤ) (x : Tangent) :
    lift v (atSite v F j x).val = shift v.system (embed (site j x)) (lift v F.val) :=
  Lp.ext ((lift_shift v (site j x) F).trans
    (Lp.coeFn_compMeasurePreserving _ (move_preserving v.system.normalized _)).symm)

theorem point_pair (v : Model Q Δ m A) (z : space Q Δ) (F : regular v.fixed)
    (t : ℕ) (j : ℤ) (x y : Tangent) :
    ⟪lift v (atSite v F j x).val,face v.system h z t y⟫ =
      ⟪insertion v.system h z (spot t j (x-y)) unit,lift v F.val⟫ := by
  have he : spot t j (x-y) + embed (site j x) = peak t + embed (site 0 y) := by
    have hd := displacement j 0 x y
    rw [sub_zero] at hd
    rw [spot,hd]
    abel
  rw [lift_site]
  conv_rhs => rw [← (shift v.system (embed (site j x))).inner_map_map]
  rw [shift_insertion,he,real_inner_comm]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
