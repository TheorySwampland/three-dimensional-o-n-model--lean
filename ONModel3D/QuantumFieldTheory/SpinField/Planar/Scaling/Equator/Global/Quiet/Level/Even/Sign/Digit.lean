module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Matrix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Even.Sign.Unit
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Block.Region

/-! Conjugation by the sign involution preserves the support and norm of a finite digit matrix. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign

open MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open Equator.Plane (Bit)
open Equator.Plane.Bridge (Row)
open Loop.Time
open Light.Plane (Whole atom atom_ae)
open NonGaussian (betaChi)
open Recovery.Plane.Cone.Position (unit_entry)
open Recovery.Plane.Sheet.Mirror.MatrixAction (action action_sum action_unique)
open Finset
open scoped ComplexInnerProductSpace Matrix.Norms.L2Operator

attribute [local irreducible] action Light.Edge.digit

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {s : Finset Bit}

local notation "U" => unitary hν
local notation "V" => LinearIsometry.toContinuousLinearMap (LinearIsometryEquiv.toLinearIsometry (unitary hν))

theorem atom_map (x : Row s) : U (atom ν x) = atom ν (row s x) := by
  apply Subtype.ext
  apply Lp.ext
  filter_upwards [unitary_ae hν (atom ν x),
    (preserving hν).quasiMeasurePreserving.ae_eq_comp (atom_ae ν x),
    atom_ae ν (row s x)] with σ h₁ h₂ h₃
  rw [h₁,h₃]
  simp only [Function.comp_apply] at h₂ ⊢
  rw [h₂,hit_map]
  rfl

private theorem square : V * V = 1 := by
  apply ContinuousLinearMap.ext
  exact twice hν

private theorem unit_flip (x y : Row s) :
    V * action hν (Matrix.single x y 1) =
      action hν (Matrix.single (row s x) (row s y) 1) * V := by
  let L := action hν (Matrix.single x y 1)
  let R := action hν (Matrix.single (row s x) (row s y) 1)
  have hinner (a b : Whole ν) : ⟪a,U b⟫ = ⟪U a,b⟫ := by
    simpa only [twice] using ((U).inner_map_map a (U b)).symm
  have hLR : L = V * (R * V) := by
    apply Recovery.Plane.Cone.Position.ext ν s
    intro t hd a b
    have hs : s ⊆ s ∪ t := subset_union_left
    have ht : t ⊆ s ∪ t := subset_union_right
    change ⟪atom ν a,L (atom ν b)⟫ = ⟪atom ν a,U (R (U (atom ν b)))⟫
    rw [hinner,atom_map,atom_map]
    unfold L R
    rw [unit_entry hν hs ht hd rfl,unit_entry hν hs ht hd rfl,entry_map hν]
  change V * L = R * V
  rw [hLR,← mul_assoc,square,one_mul]

private theorem action_flip (M : Matrix (Row s) (Row s) ℂ) :
    V * action hν M = action hν (Matrix.reindex (row s) (row s) M) * V := by
  classical
  rw [action_sum hν M,action_sum hν (Matrix.reindex _ _ M)]
  apply ContinuousLinearMap.ext
  intro v
  simp only [mul_apply_eq_comp,sum_apply,smul_apply,map_sum,map_smul]
  conv_rhs => rw [← Equiv.sum_comp (row s)]
  refine Finset.sum_congr rfl fun x _ => ?_
  conv_rhs => rw [← Equiv.sum_comp (row s)]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hm : Matrix.reindex (row s) (row s) M (row s x) (row s y) = M x y := by
    simp [Matrix.reindex_apply,Matrix.submatrix_apply]
  rw [hm]
  exact congrArg (fun A : Whole ν →L[ℂ] Whole ν => M x y • A v) (unit_flip hν x y)

theorem digit_flip (M : Matrix (Row s) (Row s) ℂ) :
    V * Light.Edge.digit hν s M * V =
      Light.Edge.digit hν s (Matrix.reindex (row s) (row s) M) := by
  rw [action_unique hν M _ (Light.Edge.digit_strong hν _ M),
    action_unique hν _ _ (Light.Edge.digit_strong hν _ (Matrix.reindex _ _ M)),
    action_flip,mul_assoc,square,mul_one]

theorem fixed_digit {B : Finset Sweep.Site} {K : ℝ}
    {T : Whole ν →L[ℂ] Whole ν} (hT : Light.Edge.Fixed hν B K T) :
    Light.Edge.Fixed hν B K (V * T * V) := by
  obtain ⟨n,M,hM,rfl⟩ := hT
  rw [digit_flip]
  exact ⟨n,_,(Equator.Contact.Outer.Multiply.norm_reindex _ _).trans_le hM,rfl⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Even.Sign
