module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Ward.Response
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Ordinary.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Conjugate
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Spin.Leg
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Transport

/-! Both the neutral cubic labels and the spin labels are spatial
scalars. For spin labels, the projection of a single leg on the
central spin is independent of its position in the punctured ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward

open Critical Reference Filter Stress
open Letter.Packet.Field Letter.Packet.Field.Plane
open Letter.Packet.Field.Low (Setup Outer)
open Equator.Rigid (normalizedLaw normalizedKernel)
open Uniqueness.Rank.Radial.Wall.Read (space)
open QFTInfra.Foundation (Point)
open Stress.Insertion.Radial (Eigen Lowest UnitRadius flow_vector orbit scaled energy
  spatial spatial_state spatial_inner low_primary transverse_bound)
open Stress.Fusion.Odd
open Selection.Return.Local
open Smooth (Label)
open scoped Topology RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}

local notation "K" => normalizedKernel Q
local notation "G" => magneticExtension (normalizedKernel Q)
local notation "Y" => Magnet.state (normalizedKernel Q) Δ

structure Scalar (P : Label s) (z : space Q Δ) : Prop extends Represents P z where
  nonneg : 0 ≤ P.energy
  primary : Lowest z
  mirror : ∀ x : Point 2, x ≠ 0 → spatial G Δ (reflection x) z = z

theorem spin_fixed (w : Radial.System Q Δ) (i : Fin 2) {B : Tensor}
    (hB : B.transpose * B = 1) :
    spatial G Δ B (Y i) = Y i := by
  have hc := w.geometry.conformal
  have ht := (((spatial G Δ B).continuous.tendsto _).comp
    (w.geometry.limit i)).inner (𝕜 := ℝ) (tendsto_const_nhds (x := Y i))
  have he : ⟪spatial G Δ B (Y i),Y i⟫ = 1 := by
    refine tendsto_nhds_unique ht (tendsto_const_nhds.congr' ?_)
    filter_upwards [Layer.eventually_unit] with t hu
    rw [Function.comp_apply,Magnet.approach,Layer.normalized,_root_.smul_apply,Magnet.base,
      flow_vector hc w.geometry.bounded hu,orbit,scaled,Stress.Insertion.Radial.energy]
    change 1 = ⟪spatial G Δ B ((t^Δ)⁻¹ • ((t^Δ)^1 •
      Stress.Insertion.Radial.state G Δ (fun _ => i) (t • (Magnet.leg i).point))),Y i⟫
    have hg := (Magnet.leg i).good.shrink hu.1 hu.2
    rw [pow_one,inv_smul_smul₀ (Real.rpow_pos_of_pos hu.1 _).ne',spatial_state hc hB _ hg]
    exact ((Speed.Depth.Radial.Magnetic.Spin.single_magnet w i (hg.spatial hB) i).trans (ite_eq_left rfl)).symm
  have ho : ⟪Y i,Y i⟫ = 1 := by simpa using orthonormal_iff_ite.mp w.geometry.orthonormal i i
  apply sub_eq_zero.mp
  apply (inner_self_eq_zero (𝕜 := ℝ)).mp
  rw [inner_sub_left,inner_sub_right,inner_sub_right,spatial_inner hc hB,he,ho,
    real_inner_comm (spatial G Δ B (Y i)),he,sub_self]

theorem spin (V : Band.Spectrum s 3) (p : Short.Spin.Seed v) (hf : Full K Δ)
    (hΔ : 0 ≤ Δ) (hd : Δ < 1) (i : Fin 2) :
    Scalar (Short.Spin.label V p i) (Y i) := by
  have hc := v.system.geometry.conformal
  have hb := v.system.geometry.bounded
  refine ⟨magnetic V p hf (hd.le.trans (by norm_num)) i,hΔ,?_,?_⟩
  · exact low_primary hc hb (transverse_bound hc hb) (v.system.geometry.eigen i).band hd
  exact fun x hx => spin_fixed v.system i (Geometry.reflection_orthogonal hx)

theorem cubic {he : Outer v} {z : Level s he 3} (p : Projection z)
    (w : Letter.Period.Neutral s) (V : Band.Spectrum s 3) (i : Fin r) :
    Scalar (Smooth.neutral p w i) (s.vector i) := by
  have heig := Annulus.Symmetry.mem_eigen.mp (s.mode i).1
  refine ⟨⟨heig,le_rfl,?_⟩,show (0:ℝ) ≤ 3 by norm_num,s.primary i,?_⟩
  · intro j
    rw [expansion]
    exact Response.cubic_coordinate p w V i j.val
  exact fun x hx => Vertex.reflection_fixed v.system v.orthogonal (s.mode i) (s.primary i) hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Ordinary.Ward
end
