module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Push

/-! The quarter rows of all bounded local self-adjoint operators are stable under physical transport in norm closure. Endpoint pairings can be tested along any such path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry

open UniqueCFT.Modular
open UniqueCFT.Geometry.Wedge (Motion conjugate mem_conjugate)
open UniqueCFT.Entropy.PulseWord.Algebra (anti)
open Cap.Row (self opposite)
open Cap.Local (response)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Filter Set
open scoped Topology Real InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {B D M : VonNeumannAlgebra H} {Ω x y z : H} {V : Motion H}
    {u : Cyclic B Ω} {v : Cyclic B.commutant Ω} {r : Cyclic D Ω} {t : Cyclic D.commutant Ω}
    {F G : H → ℝ}

open UniqueCFT.Geometry.Wedge (conjugate_commutant conjugate_mul conjugate_mono)
open Twist.Price (Actual)
variable {U : Motion H}
theorem push_mem (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V D ≤ B)
    (h : x ∈ (LinearMap.range (Row.quarter r t)).topologicalClosure) :
    push r t u v hv hi x ∈ (LinearMap.range (Row.quarter u v)).topologicalClosure := by
  refine map_mem_closure (push r t u v hv hi).continuous h ?_
  rintro _ ⟨X,rfl⟩
  exact ⟨send hi X,(apply_push r t u v hv hi X).symm⟩

theorem product (h₁ : conjugate U D ≤ M) (h₂ : conjugate V M ≤ B) :
    conjugate (V*U) D ≤ B := by
  rw [conjugate_mul]
  exact (conjugate_mono V h₁).trans h₂

theorem combine {W : Motion H} (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (i : Cyclic M Ω) (j : Cyclic M.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hu : U Ω = Ω) (hv : V Ω = Ω)
    (h₁ : conjugate U D ≤ M) (h₂ : conjugate V M ≤ B)
    (hW : W Ω = Ω) (h₃ : conjugate W D ≤ B) (hw : W = V*U)
    (h : x ∈ (LinearMap.range (Row.quarter r t)).topologicalClosure) :
    push r t u v hW h₃ x = push i j u v hv h₂ (push r t i j hu h₁ x) := by
  subst W
  exact (push_twice r t i j u v hu hv h₁ h₂ h₃ h).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry
end
