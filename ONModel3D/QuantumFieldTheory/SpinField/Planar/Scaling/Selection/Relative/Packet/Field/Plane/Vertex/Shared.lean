module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Dense
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Sphere
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Projection.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Region
import Mathlib.Tactic.Linarith

/-! The two radial maps agree on observations shared across the
sphere. On that subspace both maps preserve the full physical norm. -/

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

open Critical.Interaction (radius)
open NonGaussian (betaChi)
open Recovery.Separation.Boundary (Markov)
open Recovery.Strong.Magnetic (info)
variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}

def unit : Spacing := ⟨1,one_pos⟩

@[instance_reducible] def sphere := Projection.record radius 1 (fun n => 1/((n:ℝ)+2))

abbrev Joint (Q : FieldLaw 2) : Prop :=
  Markov (normalizedLaw Q).toMeasure (info (remote 0 unit)) (info (chamber 0 unit)) sphere

include s in
theorem joint (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p) :
    Joint Q := by
  unfold Joint
  have he : remote 0 unit = Projection.upper radius 1 := by
    ext y
    simp only [remote,unit,Projection.upper,Set.mem_ofPred_eq,sub_zero]
  have hi : chamber 0 unit = Projection.lower radius 1 := by
    ext y
    simp only [chamber,unit,Projection.lower,Set.mem_ofPred_eq,sub_zero]
  rw [he,hi]
  exact Projection.sphere s hν hS hp hQ

abbrev Shared (Q : FieldLaw 2) := lpMeas ℝ ℝ sphere 2 (normalizedLaw Q).toMeasure

variable (h : Joint Q)

def interior : Shared Q →ₗ[ℝ] Radial.interior Q 0 unit :=
  (Shared Q).subtype.codRestrict _ fun x =>
    (chamber_mem s 0 unit _).mpr (((h.shared _ (Lp.memLp x.val)).mp
      (mem_lpMeas_iff_aestronglyMeasurable.mp x.property)).2)

def exterior : Shared Q →ₗ[ℝ] Radial.exterior s 0 unit :=
  (Shared Q).subtype.codRestrict _ fun x =>
    (remote_mem s 0 unit _).mpr (((h.shared _ (Lp.memLp x.val)).mp
      (mem_lpMeas_iff_aestronglyMeasurable.mp x.property)).1)

theorem common (x : Shared Q) :
    Radial.inward s 0 unit (interior s h x) = Radial.outward s 0 unit (exterior s h x) ∧
    ‖Radial.inward s 0 unit (interior s h x)‖ = ‖x‖ := by
  let a := Radial.inward s 0 unit (interior s h x)
  let b := Radial.outward s 0 unit (exterior s h x)
  have ha : ‖a‖ ≤ ‖x‖ := Radial.inward_norm ..
  have hb : ‖b‖ ≤ ‖x‖ := Radial.outward_norm ..
  have he : ⟪a,b⟫ = ‖x‖^2 :=
    (Radial.pairing s 0 unit (interior s h x) (exterior s h x)).symm.trans
      (real_inner_self_eq_norm_sq x.val)
  have hd : ‖a-b‖^2 ≤ 0 := by
    rw [norm_sub_sq_real,he]
    linarith only [pow_le_pow_left₀ (norm_nonneg _) ha 2,pow_le_pow_left₀ (norm_nonneg _) hb 2]
  have ht : a = b := sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp (le_antisymm hd (sq_nonneg _))))
  rw [← ht,real_inner_self_eq_norm_sq] at he
  exact ⟨ht,(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp he⟩

def read : Shared Q →ₗᵢ[ℝ] space Q Δ :=
  ⟨(Radial.inward s 0 unit).toLinearMap.comp (interior s h),fun x => (common s h x).2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
