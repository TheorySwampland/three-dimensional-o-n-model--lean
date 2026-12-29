module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Low.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Face
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Unique.Cross
import Mathlib.Tactic.Linarith

/-! At separated balls replace the first reading by the insertion of
its leading primary. The error is the product of the actual reading
and its distance from that primary on the common sphere. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low

open Critical MeasureTheory Filter Stress Reference Meet.Reading
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point Config radius)
open Letter.Packet.Field Letter.Packet.Field.Plane.Vertex
open Letter.Packet.Field.Low (Observation Outer)
open Letter.Packet.Field.Plane (lift lift_expand word offset)
open Stress.Insertion.Radial (Eigen Lowest)
open Annulus.Symmetry (fixedEigen mem_eigen)
open Annulus.Symmetry.Physical.Translation (shift)
open Stress.Fixed.Construction.Mesh.Root (embed)
open LocalTest (regular)
open Meet.Restart.Layer (slice_summable slice_hasSum)
open scoped Topology RealInnerProductSpace Classical
open Stress.Insertion.Radial (UnitRadius)

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ d : ℝ} (s : Radial.System Q Δ) {m : ℕ} {v : Model Q Δ m A}
    {z : space Q Δ} (h : Joint Q)
local notation "G" => magneticExtension (normalizedKernel Q)

theorem chart_exchange {x : Point 2} {r R : Spacing} (hz : Eigen G Δ d z)
    (hr : r.val ≤ R.val) {Y : Radial.Ambient Q} (hy : Y ∈ Radial.exterior s x R) :
    (r.val^d)⁻¹ * ⟪chart s h x r z,Y⟫ = (R.val^d)⁻¹ * ⟪chart s h x R z,Y⟫ := by
  let t : Spacing := ⟨r.val/R.val,div_pos r.property R.property⟩
  have ht : UnitRadius t.val := ⟨t.property,(div_le_one R.property).mpr hr⟩
  have he : r.val = R.val*t.val := (mul_div_cancel₀ _ R.property.ne').symm
  have hc := Radial.crossed s x he ht.2 ⟨_,chart_inside s x r h z⟩ ⟨_,hy⟩
  rw [chart_inward,hz _ ht,real_inner_smul_left] at hc
  rw [hc,chart_outer s x R h z ⟨_,hy⟩,he,Real.mul_rpow R.property.le t.property.le,mul_inv,
    mul_assoc,inv_mul_cancel_left₀ (Real.rpow_pos_of_pos t.property d).ne']

theorem apart_exterior {x y : Point 2} {r R : Spacing}
    (hd : r.val + R.val < Critical.Interaction.radius (x-y)) :
    Radial.interior Q x r ≤ Radial.exterior s y R := by
  unfold Radial.interior
  rw [Current.Lattice.Unique.regionSpace_ball s.regular.products s.regular s.moments]
  refine Current.Lattice.Unique.regionSpace_le_outer _ _ _ _ fun z hz => ?_
  have ht : Critical.Interaction.radius (x-y) ≤
      Critical.Interaction.radius (z-x) + Critical.Interaction.radius (z-y) :=
    Current.Lattice.Unique.radius_triangle x y z
  change Critical.Interaction.radius (z-x) < r.val at hz
  linarith only [ht,hd,hz]

theorem insertion_unit (z : space Q Δ) (x : Point 2) :
    insertion s h z x unit = chart s h x unit z := by
  rw [insertion,show unit.val = 1 from rfl,one_pow,inv_one,one_smul]

theorem separated (v : Model Q Δ m A) {N : ℕ} (f g : (↥(box N) → A) → ℝ) (i : Site)
    (hi : (Model.ball N).val + (Model.ball N).val < ‖i‖) :
    ∃ F : Radial.interior Q (embed i) (Model.ball N),
      F.val = shift v.system (embed i) (lift v ((Hilbert.tests v.q).expand (box N) g)) ∧
      Radial.inward v.system (embed i) (Model.ball N) F = (v.cylinder g).read v.system ∧
      ⟪(Hilbert.tests v.q).expand (box N) f,
        Meet.Restart.Layer.translate v.homogeneous i ((Hilbert.tests v.q).expand (box N) g)⟫ =
        ⟪lift v ((Hilbert.tests v.q).expand (box N) f),F.val⟫ := by
  have hg : (N:ℝ)+N < ‖i‖ := by
    change 2*((N:ℝ)+1) + 2*((N:ℝ)+1) < ‖i‖ at hi
    linarith only [hi,Nat.cast_nonneg (α := ℝ) N]
  obtain ⟨F,hF,hR⟩ := offset v.system (v.cylinder g) (embed i)
  have hp := Annulus.move_preserving v.system.normalized (embed i)
  refine ⟨F,Lp.ext (hF.trans ?_),hR,?_⟩
  · exact ((Lp.coeFn_compMeasurePreserving _ hp).trans
      (hp.quasiMeasurePreserving.ae_eq_comp (lift_expand v N g))).symm
  rw [word v f g i hg,L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [lift_expand v N f,hF] with ω h₁ h₂
  simp only [Real.inner_apply,h₁,h₂,Function.comp_apply]

theorem compare (v : Model Q Δ m A) (hz : Eigen G Δ d z) {N : ℕ}
    (f : (↥(box N) → A) → ℝ) (i : Site)
    (hi : (Model.ball N).val + (Model.ball N).val < ‖i‖) :
    |⟪(Hilbert.tests v.q).expand (box N) f,
        Meet.Restart.Layer.translate v.homogeneous i ((Hilbert.tests v.q).expand (box N) f)⟫ -
      ⟪insertion v.system h z (-embed i) unit,
        lift v ((Hilbert.tests v.q).expand (box N) f)⟫| ≤
      ‖(v.cylinder f).read v.system - ((Model.ball N).val^d)⁻¹ • z‖ *
        ‖(v.cylinder f).read v.system‖ := by
  let s := v.system
  let L := lift v ((Hilbert.tests v.q).expand (box N) f)
  obtain ⟨F,hF,hR,he⟩ := separated v f f i hi
  have hr : (Model.ball N).val + (Model.ball N).val <
      Critical.Interaction.radius (embed i - 0) := by
    rw [sub_zero]
    exact hi.trans_le ((Stress.Fixed.Construction.Mesh.Height.embed_norm i).symm.le.trans
      (Collision.norm_le_radius _))
  have hd : (Model.ball N).val + (Model.ball N).val <
      Critical.Interaction.radius (0 - embed i) := by
    rwa [zero_sub,Geometry.interaction_radius,Geometry.radius_neg,← sub_zero (embed i)]
  let P := (v.cylinder f).vector s
  let Y : Radial.interior Q 0 (Model.ball N) :=
    ((Model.ball N).val^d)⁻¹ • ⟨_,chart_inside s 0 (Model.ball N) h z⟩
  have hP : L = P.val :=
    Lp.ext ((lift_expand v N f).trans ((v.cylinder f).represents s).symm)
  have hY : Radial.inward s 0 (Model.ball N) (P-Y) =
      (v.cylinder f).read s - ((Model.ball N).val^d)⁻¹ • z := by
    rw [map_sub,map_smul,chart_inward]
    rfl
  have ho : F.val ∈ Radial.exterior s 0 (Model.ball N) := apart_exterior s hr F.property
  have hone : unit.val ≤ (Model.ball N).val := by
    change (1:ℝ) ≤ 2*((N:ℝ)+1)
    linarith only [Nat.cast_nonneg (α := ℝ) N]
  have hu : ⟪Y.val,F.val⟫ = ⟪insertion s h z (-embed i) unit,L⟫ := by
    have hc := chart_exchange s h hz hone ho
    rw [show unit.val = 1 from rfl,Real.one_rpow,inv_one,one_mul,← insertion_unit] at hc
    have ht := (shift s (embed i)).inner_map_map (insertion s h z (-embed i) unit) L
    rw [shift_insertion,neg_add_cancel,← hF,hc] at ht
    rw [← ht]
    exact real_inner_smul_left _ _ _
  have hb := Radial.disjoint s hd (P-Y) F
  rw [hY,hR] at hb
  refine le_trans (le_of_eq ?_) hb
  rw [he,← hu,Submodule.coe_sub,inner_sub_left,← hP]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Low
end
