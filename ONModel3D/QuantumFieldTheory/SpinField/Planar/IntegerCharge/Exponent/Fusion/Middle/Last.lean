module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Extract
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Iterate

/-! Resolve both endpoints before taking the weak limits of the
intermediate vectors. The same kernel includes the fixed unit scale,
labelled by the principal ultrafilter at one. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open Window (Patch Bounded bill)
open Weak (End)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ α : ℝ}
    {H M : ℝ} {P Q : Pair} {G : Table H}

theorem last_kernel (hg : Family ν z μ Δ α H M P Q G) (C D : End) :
    ∃ K : Label H → Label H → ℝ, Bounded (charge μ Δ H M) K ∧
      ∀ (A B : Option End) (X Y : Patch H),
        Tendsto (fun x : SplitIndex => G x.2.1 x.2.2⁻¹ (x.1.1⁻¹,X) (x.1.2⁻¹,Y))
          (outside C D A B) (𝓝 (K (A,X) (B,Y))) := by
  obtain ⟨J,hJ,hlim⟩ := Bounded.cluster (Weak.join C.path D.path)
    (A := fun x => G x.1 x.2⁻¹) (d := bill μ Δ H M)
    (Eventually.of_forall fun x => (hg.bounded x.1 x.2⁻¹).pos)
    (Eventually.of_forall fun x => (hg.bounded x.1 x.2⁻¹).symm)
    (fun w => Eventually.of_forall fun x => (hg.bounded x.1 x.2⁻¹).bound w)
  obtain ⟨K,hK,ht⟩ := Weak.extract hJ (fun w : Label H => path w.1) target
    (c := charge μ Δ H M) (fun _ => Eventually.of_forall fun _ => le_rfl)
  refine ⟨K,hK,fun A B X Y => ?_⟩
  exact Weak.iterated (f := fun a b : ℝ × ℝ => G b.1 b.2⁻¹ (a.1⁻¹,X) (a.2⁻¹,Y))
    (ht (A,X) (B,Y)) (Eventually.of_forall fun a => hlim (a.1⁻¹,X) (a.2⁻¹,Y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
