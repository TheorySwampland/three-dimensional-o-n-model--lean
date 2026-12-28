module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Entry

/-! The insertion associated with an unnormalized measurable bin
recovers its own conditional mass by composing with its adjoint. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs.Bin

open Split (Mask Space Cells Rim Core Column Multiple rim)
open Cross.Plane (State)
open ContinuousLinearMap (adjoint)
open InnerProductSpace (rankOne rankOne_apply)

variable {S : Mask h} {J : Type} [Fintype J] (b : Bin S J)

omit [Fintype J] in
theorem piece_le (z : Split.Outer S) (j : J) : ‖b.piece z j‖ ≤ 1 := by
  refine le_trans ?_ ((column S).unit z).le
  refine Lp.norm_le_norm_of_ae_le ?_
  have hs : ⇑(b.piece z j) =ᵐ[prior (Core S)] (b.region z j).indicator ((column S).wave z) :=
    MemLp.coeFn_toLp _
  filter_upwards [hs] with x hx
  rw [hx]
  by_cases he : x ∈ b.region z j <;> simp [he]

def unscaled : Cells S J where
  bin z := ⟨b.piece z,b.piece_le z,b.orthogonal z⟩
  measurable := b.family.aestronglyMeasurable

variable (hh : 1 ≤ h)

def raw (j : J) := (column S).insert b.unscaled hh j

theorem raw_ae (j : J) (x : State) :
    ∀ᵐ p ∂Split.law S, rim S hh (b.raw hh j x) p =
      ⟪(column S).wave p.2,rim S hh x p⟫_ℝ • b.piece p.2 j :=
  Split.actual_ae hh ((column S).place b.unscaled j) x

theorem raw_adjoint (j : J) (x : State) :
    ∀ᵐ p ∂Split.law S, rim S hh (adjoint (b.raw hh j) x) p =
      ⟪b.piece p.2 j,rim S hh x p⟫_ℝ • (column S).wave p.2 :=
  (column S).adjoint_insert b.unscaled hh j x

theorem triple (j : J) (x : State) :
    Multiple S hh (b.raw hh j (adjoint (b.raw hh j) (b.raw hh j x)))
      (b.raw hh j x) (fun p => ‖b.piece p.2 j‖^2) := by
  filter_upwards [b.raw_ae hh j (adjoint (b.raw hh j) (b.raw hh j x)),
    b.raw_adjoint hh j (b.raw hh j x),b.raw_ae hh j x] with p he hf hg
  rw [he,hf,hg,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,(column S).unit,one_pow,mul_one,smul_smul,mul_comm]

theorem triple_back (j : J) (x : State) :
    Multiple S hh (adjoint (b.raw hh j) (b.raw hh j (adjoint (b.raw hh j) x)))
      (adjoint (b.raw hh j) x) (fun p => ‖b.piece p.2 j‖^2) := by
  filter_upwards [b.raw_adjoint hh j (b.raw hh j (adjoint (b.raw hh j) x)),
    b.raw_ae hh j (adjoint (b.raw hh j) x),b.raw_adjoint hh j x] with p he hf hg
  rw [he,hf,hg,real_inner_smul_right,real_inner_smul_right,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq,(column S).unit,one_pow,mul_one,smul_smul,mul_comm]

end Gibbs.Bin

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
