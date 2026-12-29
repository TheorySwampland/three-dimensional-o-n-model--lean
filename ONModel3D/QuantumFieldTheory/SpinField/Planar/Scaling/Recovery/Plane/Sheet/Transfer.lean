module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Embedding
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Ultra.Adjoint

/-! Row-dependent contractions on the full plane and their adjoints
intertwine with the embedding in the finite-plane ultraproduct. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Transfer

open Scaling Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open Equator.Loop.Time
open Light.Plane (Whole family restrict transfer transfer_norm transfer_error return_limit)
open Light.Ultra (Space sections operators vector operator operator_vector act_apply)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (B : ℕ → Whole ν →L[ℂ] Whole ν) (hB : ∀ n, ‖B n‖ ≤ 1)

/-- The given whole-plane contractions as a bounded operator section. -/
def whole : operators (family ν) := ⟨B,1,hB⟩

/-- At each finite index use the contraction for its scale. -/
def layer : operators Light.Wave.Layer :=
  ⟨fun p => transfer (B p.1) p,1,fun p => (transfer_norm (B p.1) p).trans (hB p.1)⟩

theorem transfer_adjoint (A : Whole ν →L[ℂ] Whole ν) (p : Light.Index) :
    (transfer A p).adjoint = transfer A.adjoint p := by
  simp only [transfer,ContinuousLinearMap.adjoint_comp,ContinuousLinearMap.adjoint_adjoint,
    ContinuousLinearMap.comp_assoc]

variable {B} {U : Ultrafilter ℕ} {V : Ultrafilter Light.Index}

theorem intertwine_vector (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (hB : ∀ n, ‖B n‖ ≤ 1) (x : sections (family ν)) :
    operator V (layer B hB) (Light.Plane.embed hν hv (vector U x)) =
      Light.Plane.embed hν hv (operator U (whole B hB) (vector U x)) := by
  rw [Light.Plane.embed_vector,operator_vector,operator_vector,Light.Plane.embed_vector]
  apply Light.Plane.vector_of_row_error hv
  intro i
  have hr : Tendsto (fun p => ‖transfer (B i) p (restrict ν p (x.val i)) -
      restrict ν p (B i (x.val i))‖) (Light.mesh (pure i)) (𝓝 0) :=
    squeeze_zero (fun _ => norm_nonneg _) (fun p => transfer_error (B i) p (hB i) (x.val i))
      (tendsto_iff_norm_sub_tendsto_zero.mp (return_limit hν (pure i) (x.val i)))
  refine hr.congr' ?_
  apply Light.eventually_mesh.mpr
  apply eventually_pure.mpr
  refine Eventually.of_forall fun n => Eventually.of_forall fun k => ?_
  simp only [act_apply,Light.Plane.push_apply,layer,whole]

theorem intertwine (hν : IsFreeBoundaryState betaChi ν) (hv : (V : Filter Light.Index) ≤ Light.mesh U)
    (hB : ∀ n, ‖B n‖ ≤ 1) (x : Space U (family ν)) :
    operator V (layer B hB) (Light.Plane.embed hν hv x) =
      Light.Plane.embed hν hv (operator U (whole B hB) x) :=
  (Light.Ultra.dense_vector U (E := family ν)).induction_on (p := fun y =>
    operator V (layer B hB) (Light.Plane.embed hν hv y) =
      Light.Plane.embed hν hv (operator U (whole B hB) y)) x
    (isClosed_eq ((operator V (layer B hB)).continuous.comp (Light.Plane.embed hν hv).continuous)
      ((Light.Plane.embed hν hv).continuous.comp (operator U (whole B hB)).continuous))
    (intertwine_vector hν hv hB)

theorem intertwine_adjoint (hν : IsFreeBoundaryState betaChi ν)
    (hv : (V : Filter Light.Index) ≤ Light.mesh U) (hB : ∀ n, ‖B n‖ ≤ 1)
    (x : Space U (family ν)) :
    (operator V (layer B hB)).adjoint (Light.Plane.embed hν hv x) =
      Light.Plane.embed hν hv ((operator U (whole B hB)).adjoint x) := by
  let C (n : ℕ) := (B n).adjoint
  have hC (n : ℕ) : ‖C n‖ ≤ 1 := by
    change ‖(B n).adjoint‖ ≤ 1
    rw [ContinuousLinearMap.adjoint.norm_map]
    exact hB n
  have hwhole : operator U (whole C hC) = (operator U (whole B hB)).adjoint :=
    Light.Ultra.operator_adjoint U (Eventually.of_forall fun _ => rfl)
  have hlayer : operator V (layer C hC) = (operator V (layer B hB)).adjoint :=
    Light.Ultra.operator_adjoint V (Eventually.of_forall fun p => (transfer_adjoint (B p.1) p).symm)
  rw [← hwhole,← hlayer]
  exact intertwine hν hv hC x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Sheet.Transfer
end
