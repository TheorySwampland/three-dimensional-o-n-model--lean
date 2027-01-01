module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Carry.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Log.Payment
import Mathlib.Tactic.Linarith

/-! One common exterior cancellation identity produces the coefficient table of the hyperbolic window estimate, even if the two principal disk entries have been approximated independently. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient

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
open Twist.Log (Panel)
variable {k N : ℕ} {L σ d m e C ε : ℝ}
    {f : Twist.Book.Index k N → H → ℝ} {a : Bool → ℂ}


def budget (L σ d m e C ε : ℝ) (a : Bool → ℂ) (z : ℂ) : Twist.Book.Index k N → Prop
  | .inl b => ‖z - a b‖ ≤ ε/2
  | .inr (.inl _) => ‖z‖ ≤ Twist.Log.payment L σ d m (Twist.Fan.width k N) C
  | .inr (.inr ⟨n,_⟩) => ‖z‖ ≤ Twist.Log.payment L σ d m
      (Twist.Fan.width k n.val) (C * (Twist.Fan.relative N n.val)^e)

theorem panel (u : Cyclic B Ω) (v : Cyclic B.commutant Ω)
    (hv : V Ω = Ω) (hi : conjugate V D ≤ B)
    (hz : ∀ Y : self D.commutant, ∑ i, Twist.Book.sign i * response (f i) Ω (Y.val Ω) = 0)
    (hh : ∀ i, ∃ y, Actual u v (f i ∘ V.symm) y ∧ budget L σ d m e C ε a ⟪x,y⟫_ℂ i) :
    ∃ z, Panel k N L σ d m e C z ∧
      ‖z (.inl true) - z (.inl false) - (a true - a false)‖ ≤ ε := by
  choose y hy he using hh
  refine ⟨fun i => ⟪x,y i⟫_ℂ,⟨Carry.common u v hv hi _ f hz y hy x,
    fun j => he (.inr (.inl j)),fun n j => he (.inr (.inr ⟨n,j⟩))⟩,?_⟩
  dsimp only
  rw [sub_sub_sub_comm]
  exact (norm_sub_le ..).trans ((add_le_add (show ‖_ - a true‖ ≤ ε/2 from he (.inl true))
    (show ‖_ - a false‖ ≤ ε/2 from he (.inl false))).trans_eq (add_halves ε))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Coefficient
end
