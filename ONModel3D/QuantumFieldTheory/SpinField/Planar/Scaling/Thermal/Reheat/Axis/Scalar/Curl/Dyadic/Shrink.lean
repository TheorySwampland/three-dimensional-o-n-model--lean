module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic.Predict
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Moving.Flow

/-! Physical dilation of arbitrary square-integrable observations
in the unit ball. The action is fixed on finite rows of tests
and commutes with contraction onto the magnetic radial space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic

open Critical Critical.Interaction MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Stress.Shear.Net (localSpace)
open Stress.Shear.Net.Window (Atom placed reflected placed_total reflected_isometry)
open Stress.Shear.Net.Packet (inclusion inclusion_dense linear linear_apply)
open Infrared.Moving (Chart word word_inside placed_word)
open Planar.Recovery.Layer.Match.Sphere (unit)
open scoped InnerProductSpace

variable {μ : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Planar.Recovery.Layer.Match.Sphere renaming Row → Reading
open Planar.Recovery.Layer.Match.Sphere.Row (pair_move)

abbrev Table (μ : FieldLaw 2) := {X : Reading // X.inside ∧ X.square μ}

variable (h : Chart μ K Δ)

def row (X : Table μ) : Stress.Shear.Net.Space μ :=
  h.localRow X.property.1 X.property.2

theorem total : Interior μ = (Submodule.span ℝ (Set.range (row h))).topologicalClosure := by
  apply le_antisymm
  · refine (placed_total h.regular h.moments Δ 0 unit).le.trans
      (Submodule.topologicalClosure_mono (Submodule.span_mono ?_))
    rintro _ ⟨a,rfl⟩
    have hv := placed_word h.regular.products Δ a
    refine ⟨⟨word a.val,word_inside a.property,hv.square⟩,?_⟩
    apply Lp.ext
    exact (show _ =ᵐ[μ.toMeasure] (word a.val).apply from h.local_value _ _).trans
      (show _ =ᵐ[μ.toMeasure] (word a.val).apply from hv).symm
  refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.mpr ?_)
    (Submodule.isClosed_topologicalClosure _)
  rintro _ ⟨X,rfl⟩
  exact (h.localRow X.property.1 X.property.2).property

def half : Spacing := ⟨1/2,by norm_num⟩

theorem half_le : half.val ≤ 1 := by norm_num [half]

def smaller (X : Table μ) : Interior μ :=
  h.localRow (X.property.1.shrink Δ half_le) (h.shrink_square X.property.1 X.property.2 half)

theorem row_inner (X Y : Table μ) :
    ⟪smaller h X,smaller h Y⟫_ℝ = ⟪row h X,row h Y⟫_ℝ := by
  change ⟪(smaller h X).val,(smaller h Y).val⟫_ℝ = _
  unfold smaller row
  rw [(h.local_value _ _).inner (h.local_value _ _),
    (h.local_value _ _).inner (h.local_value _ _)]
  exact (pair_move h.covariance X.property.1.good.compact
    Y.property.1.good.compact half 0).symm

local instance : CompleteSpace (Interior μ) :=
  (Submodule.isClosed_topologicalClosure _).completeSpace_coe

def shrink : Interior μ →L[ℝ] Interior μ :=
  linear (total h) (smaller h)

theorem shrink_row (X : Table μ) :
    shrink h (h.localRow X.property.1 X.property.2) = smaller h X :=
  Stress.Shear.Net.Packet.single (total h) (g := row h) (fun _ _ => rfl)
    (row_inner h) _ X rfl

theorem contract_shrink (P : Interior μ) :
    h.contract (shrink h P) = Stress.Insertion.Radial.flow (Stress.magneticExtension K) Δ half.val (h.contract P) := by
  refine (inclusion_dense (total h)).induction_on (p := fun x =>
    h.contract (shrink h x) = Stress.Insertion.Radial.flow (Stress.magneticExtension K) Δ half.val (h.contract x))
    P (isClosed_eq (by fun_prop) (by fun_prop)) fun p => ?_
  induction p using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add,map_add,map_add,hx,hy,map_add,map_add]
  | single X a =>
    have he : inclusion (total h) (Finsupp.single X a) =
        a • h.localRow X.property.1 X.property.2 := by
      apply Subtype.ext
      change Finsupp.linearCombination ℝ (row h) (Finsupp.single X a) = _
      rw [Finsupp.linearCombination_single]
      rfl
    rw [he,map_smul,shrink_row h X,map_smul,map_smul,map_smul]
    exact congrArg (a • ·) (h.project_flow X.property.1 X.property.2 half_le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Curl.Dyadic
end
