module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Actual
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Scalar.Motion
public import UniqueCFT.Conformal.Modular.Limit.Base

/-! A vacuum-preserving motion carrying a small disk into a larger one induces a continuous linear map of their quarter rows. -/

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

def push (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V D ≤ B) : H →L[ℂ] H :=
  (enlarge hi (cyclic_conjugate r hv rfl)
    (cyclic_conjugate t hv (conjugate_commutant ..).symm) u v).comp
      V.toContinuousLinearEquiv.toContinuousLinearMap

def send (hi : conjugate V D ≤ B) (X : self D) : self B := widen hi (move rfl X)

theorem send_val (hv : V Ω = Ω) (hi : conjugate V D ≤ B) (X : self D) :
    (send hi X).val Ω = V (X.val Ω) := by
  change V (X.val (V.symm Ω)) = _
  rw [V.symm_apply_eq.mpr hv.symm]

theorem apply_push (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V D ≤ B) (X : self D) :
    push r t u v hv hi (Row.quarter r t X) = Row.quarter u v (send hi X) := by
  have i := cyclic_conjugate r hv rfl
  have j := cyclic_conjugate t hv (conjugate_commutant ..).symm
  change enlarge hi i j u v (V (Row.quarter r t X)) = _
  rw [move_quarter r t i j rfl hv,quarter_widen]
  rfl

theorem push_actual (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V D ≤ B) (h : Actual r t F x) :
    Actual u v (F ∘ V.symm) (push r t u v hv hi x) :=
  actual hi u v (moved (cyclic_conjugate r hv rfl)
    (cyclic_conjugate t hv (conjugate_commutant ..).symm) rfl hv h)

theorem push_twice (r : Cyclic D Ω) (t : Cyclic D.commutant Ω)
    (i : Cyclic M Ω) (j : Cyclic M.commutant Ω)
    (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hu : U Ω = Ω) (hv : V Ω = Ω)
    (h₁ : conjugate U D ≤ M) (h₂ : conjugate V M ≤ B)
    (h₃ : conjugate (V*U) D ≤ B)
    (h : x ∈ (LinearMap.range (Row.quarter r t)).topologicalClosure) :
    push i j u v hv h₂ (push r t i j hu h₁ x) =
      push r t u v (show (V*U) Ω = Ω from (congrArg V hu).trans hv) h₃ x := by
  let A := (push i j u v hv h₂).comp (push r t i j hu h₁)
  let E := push r t u v (show (V*U) Ω = Ω from (congrArg V hu).trans hv) h₃
  have he : IsClosed {x : H | A x = E x} := isClosed_eq A.continuous E.continuous
  refine closure_minimal ?_ he h
  rintro _ ⟨X,rfl⟩
  change A (Row.quarter r t X) = E (Row.quarter r t X)
  unfold A E
  rw [ContinuousLinearMap.comp_apply,apply_push,apply_push,apply_push]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Carry
end
