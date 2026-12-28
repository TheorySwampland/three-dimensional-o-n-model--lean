module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Ordered.Packet

/-! Both endpoint shapes and all three intermediate windows can be
chosen in one annulus, including when the test shape is repeated. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle

open Filter
open Estimate (Pair)
open Ordered (Shape)
open Weak (Safe)

theorem room {P X Y Q T : Pair} (hP : Safe P) (hX : Safe X) (hY : Safe Y)
    (hQ : Safe Q) (hT : Safe T) :
    ∃ H : ℝ, 1 ≤ H ∧ Shape H P ∧ Shape H Q ∧ Room H X ∧ Room H Y ∧ Room H T := by
  let E : Set Pair := {P,X,Y,Q,T}
  have hf : E.Finite := by simp [E]
  have hi : ∀ x ∈ E, Safe x := by simp [E,hP,hX,hY,hQ,hT]
  obtain ⟨H,hH,hs⟩ := Ordered.together hf.isCompact hi
  have hr {x : Pair} (hx : x ∈ E) : Room H x :=
    hs.filter_mono (nhds_le_nhdsSet hx)
  exact ⟨H,hH,hs.self_of_nhdsSet P (by simp [E]),hs.self_of_nhdsSet Q (by simp [E]),
    hr (by simp [E]),hr (by simp [E]),hr (by simp [E])⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Fusion.Middle
