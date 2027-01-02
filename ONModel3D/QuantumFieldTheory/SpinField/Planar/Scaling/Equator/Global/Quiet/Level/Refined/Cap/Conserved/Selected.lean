module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Conserved.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Spin.Selection

/-! A nonzero allowed axial coefficient in the magnetic sector has strictly greater than unit twist whenever its integer spin is at least three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved

open Critical NonGaussian QFTInfra.CFT
open Stress.Insertion.Radial
open Selection.Letter.Packet.Field.Radial (System)
open Equator.Rigid (normalizedKernel)
open Ward.Spin (allowed mem_axial)

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest}
    {Q : FieldLaw 2} {Δ d : ℝ} {m : ℕ}
local notation "G" => Stress.magneticExtension (normalizedKernel Q)
variable (s : System Q Δ)

theorem axial_generator {v : Primary G Δ d}
    (hf : ∀ B : Stress.Tensor, B.transpose * B = 1 → B.mulVec (axis 0) = axis 0 →
      spatial G Δ B v.val = v.val) :
    (angles s.geometry.conformal s.geometry.bounded d).Z v = 0 := by
  let R := Stress.Insertion.Radial.turns s.geometry.conformal s.geometry.bounded d
  refine (R.Z.velocity v).unique ((hasDerivAt_const 0 v).congr_of_eventuallyEq ?_)
  refine Filter.Eventually.of_forall fun t => Subtype.ext ?_
  exact hf _ (plane_orthogonal (by decide : (1:Fin 3) ≠ 2) (-t)) (by
    rw [plane_mulVec]
    simp [Stress.Insertion.Radial.plane,axis])

theorem strict (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hQ : Q ∈ clusterLaws ν S p)
    {U : Submodule ℝ (Space G Δ)} (hU : U ≤ Visibility.monochrome Q Δ)
    (hm : 3 ≤ m) {v : Primary G Δ d} (hv : v ∈ allowed s U d)
    (he : (angles s.geometry.conformal s.geometry.bounded d).C v = ((m:ℝ)*(m+1)) • v) :
    (m:ℝ)+1 < d := by
  have hb := bound _ (angular_positive s.geometry.conformal s.geometry.bounded d)
    hv.2.1 (show 1 ≤ (m:ℝ) by exact_mod_cast (show 1 ≤ m by omega)) he
  refine lt_of_le_of_ne hb ?_
  intro h
  subst d
  obtain ⟨hu,hf,hi⟩ := mem_axial.mp hv.1
  exact hv.2.1 (higher hν hS hp hQ s hm v he (axial_generator s hf) (hU hu) hi)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Conserved
end
