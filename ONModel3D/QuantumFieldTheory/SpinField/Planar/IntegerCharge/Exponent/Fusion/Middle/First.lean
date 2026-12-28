module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Extract
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Weak.Iterate

/-! Resolve the outer endpoint first. At fixed inner radius, take
both intermediate weak limits in one Hilbert space. The resulting
kernel still satisfies the same diagonal bound as the inner radius
varies. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Scaling Scaling.Collision Filter
open Estimate (Pair)
open Window (Patch Bounded bill)
open Weak (End)
open scoped Topology

variable {ν : State} {z : UnitFn} {μ : FieldLaw 2} {Δ α H M : ℝ}
  {P Q : Pair} {G : Table H}

private theorem along {I : Type} {c : I → ℝ} (A : End) (F : ℝ → I → I → ℝ)
    (hf : ∀ r, Bounded c (F r)) :
    ∃ K, Bounded c K ∧ ∀ i j, Tendsto (fun r => F r i j) A.F (𝓝 (K i j)) :=
  Bounded.cluster A.path (A := F) (Eventually.of_forall fun r => (hf r).pos)
    (Eventually.of_forall fun r => (hf r).symm)
    (fun i => Eventually.of_forall fun r => (hf r).bound i)

theorem first_kernel (hg : Family ν z μ Δ α H M P Q G) (Z D : End) :
    ∃ K : Label H → Label H → ℝ, Bounded (charge μ Δ H M) K ∧
      ∀ (A B : End) (X Y : Patch H),
        Tendsto (fun x : QuadIndex => G x.1⁻¹ x.2.2⁻¹ (x.2.1.1⁻¹,X) (x.2.1.2⁻¹,Y))
          (inside Z A B D) (𝓝 (K (some A,X) (some B,Y))) := by
  choose L hl hd using fun r : ℝ =>
    along D (fun d => G r⁻¹ d⁻¹) (fun d => hg.bounded r⁻¹ d⁻¹)
  choose W hw ht using fun r : ℝ =>
    Weak.extract (hl r) (fun w : Label H => path w.1) target (c := charge μ Δ H M)
      (fun _ => Eventually.of_forall fun _ => le_rfl)
  obtain ⟨K,hk,hz⟩ := along Z W hw
  refine ⟨K,hk,fun A B X Y => ?_⟩
  refine Weak.iterated (f := fun r (x : (ℝ × ℝ) × ℝ) =>
      G r⁻¹ x.2⁻¹ (x.1.1⁻¹,X) (x.1.2⁻¹,Y))
    (hz (some A,X) (some B,Y)) (Eventually.of_forall fun r => ?_)
  exact Weak.iterated (f := fun (u : ℝ × ℝ) d => G r⁻¹ d⁻¹ (u.1⁻¹,X) (u.2⁻¹,Y))
    (ht r (some A,X) (some B,Y))
    (Eventually.of_forall fun u => hd r (u.1⁻¹,X) (u.2⁻¹,Y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
