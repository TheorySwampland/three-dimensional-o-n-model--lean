module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Isometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank.Radial.Wall.Cylinder

/-! A bounded interior observation can prepare the full prescribed
projection onto any finite radial energy band. No upper bound on
the size of that observation is required in advance. -/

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

open Stress.Insertion.Radial (Band)
open Thermal.Bond (probe)

def bounded (Q : FieldLaw 2) : Submodule ℝ (Radial.interior Q 0 unit) where
  carrier := {x | ∃ C : ℝ, ∀ᵐ ω ∂(normalizedLaw Q).toMeasure, |x.val ω| ≤ C}
  zero_mem' := by
    refine ⟨0,?_⟩
    simp
  add_mem' := by
    rintro x y ⟨C,hC⟩ ⟨D,hD⟩
    refine ⟨C+D,?_⟩
    filter_upwards [hC,hD,Lp.coeFn_add x.val y.val] with ω hx hy he
    rw [Submodule.coe_add,he,Pi.add_apply]
    exact (abs_add_le ..).trans (add_le_add hx hy)
  smul_mem' := by
    rintro a x ⟨C,hC⟩
    refine ⟨|a| * C,?_⟩
    filter_upwards [hC,Lp.coeFn_smul a x.val] with ω hx he
    rw [Submodule.coe_smul_of_tower,he,Pi.smul_apply,smul_eq_mul,abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)

include s in
theorem bounded_dense : Dense (bounded Q : Set (Radial.interior Q 0 unit)) := by
  intro x
  refine Metric.mem_closure_iff.mpr fun ε he => ?_
  have hx := (chamber_mem s 0 unit x.val).mp x.property
  obtain ⟨F,hF,hx'⟩ := Uniqueness.Rank.Radial.Wall.approximate hx he
  have hv : ⇑(probe (normalizedLaw Q) F) =ᵐ[(normalizedLaw Q).toMeasure] F :=
    BoundedContinuousFunction.coeFn_toLp 2 (normalizedLaw Q).toMeasure ℝ F
  have hi := (chamber_mem s 0 unit (probe (normalizedLaw Q) F)).mpr
    (hF.measurable.aestronglyMeasurable.congr hv.symm)
  refine ⟨⟨_,hi⟩,?_,hx'⟩
  obtain ⟨C,_,hC⟩ := hF.bounded
  refine ⟨C,?_⟩
  filter_upwards [hv] with ω hω
  exact (congrArg abs hω).trans_le ((Real.norm_eq_abs _).symm.trans_le (hC ω))

private theorem finite_closed {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] (U : Submodule ℝ E) : IsClosed (U : Set E) :=
  U.isClosed_of_finiteDimensional

include s in
theorem prepare (h : Joint Q) {p : ℝ} (z : space Q Δ)
    (hz : z ∈ Band (magneticExtension (normalizedKernel Q)) Δ p) :
    ∃ F ∈ bounded Q, Radial.inward s 0 unit F - z ∈
      (Band (magneticExtension (normalizedKernel Q)) Δ p)ᗮ := by
  let W := Band (magneticExtension (normalizedKernel Q)) Δ p
  have : FiniteDimensional ℝ W := s.finite p
  let L := W.orthogonalProjectionOnto.comp (Radial.inward s 0 unit)
  let U := (bounded Q).map L.toLinearMap
  have hu : IsClosed (U : Set W) := finite_closed (E := W) U
  have hh (x : Radial.interior Q 0 unit) : L x ∈ U :=
    closure_minimal (show (bounded Q : Set (Radial.interior Q 0 unit)) ⊆
      L ⁻¹' (U : Set W) from fun y hy => ⟨y,hy,rfl⟩)
      (hu.preimage L.continuous) (bounded_dense s x)
  let X := interior s h ((identify s h).symm z)
  have he : Radial.inward s 0 unit X = z := (identify s h).apply_symm_apply z
  have hl : L X = ⟨z,hz⟩ := by
    rw [show L X = W.orthogonalProjectionOnto (Radial.inward s 0 unit X) from rfl,he]
    exact W.orthogonalProjectionOnto_mem_subspace_eq_self ⟨z,hz⟩
  obtain ⟨F,hF,hx⟩ := hh X
  have hm : W.starProjection (Radial.inward s 0 unit F) = z :=
    congrArg Subtype.val (hx.trans hl)
  refine ⟨F,hF,?_⟩
  rw [← hm]
  exact W.sub_starProjection_mem_orthogonal _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Plane.Vertex
end
