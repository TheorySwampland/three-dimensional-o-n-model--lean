module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude.Kernel
public import ONModel3D.StatisticalMechanics.Translation

/-! Translation covariance of the projected circle update. The prescribed
projection and exterior spins are translated together with the test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Activation (Record)

variable {N : ℕ+} {i j : Fin N} {D Λ J : Finset Site} {F : SpinConfiguration N → ℝ}

def moveDirections (a : Site) (D : Finset Site) :
    (↥D → Circle) ≃ᵐ (↥(move a D) → Circle) :=
  MeasurableEquiv.piCongrLeft (fun _ => Circle) (moveIndex a D)

theorem integral_moveDirections (a : Site) (D : Finset Site) (G : (↥(move a D) → Circle) → ℝ) :
    (∫ z, G (moveDirections a D z) ∂XY.product (↥D)) = ∫ z, G z ∂XY.product (↥(move a D)) := by
  have hp : MeasurePreserving (moveDirections a D) (XY.product (↥D))
      (XY.product (↥(move a D))) :=
    measurePreserving_piCongrLeft (fun _ => XY.uniform) (moveIndex a D)
  exact hp.integral_comp' G

theorem joined_moveDirections (h : i ≠ j) (a : Site) (D : Finset Site)
    (U : Record i j) (z : ↥D → Circle) :
    Charge.joined (↥(move a D)) h (inside (move a D) U,moveDirections a D z) =
      movePattern N a D (Charge.joined (↥D) h (inside D (fun x => U (a+x)),z)) := by
  funext x
  obtain ⟨t,rfl⟩ := (moveIndex a D).surjective x
  rw [movePattern_apply]
  have he : moveDirections a D z (moveIndex a D t) = z t :=
    MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ => Circle) (moveIndex a D) z t
  simp only [Charge.joined,he]
  rfl

theorem circleIntegral_shift (h : i ≠ j) (β : ℝ) (a : Site) (D : Finset Site)
    (U : Record i j) (τ : SpinConfiguration N) (F : C(SpinConfiguration N,ℝ)) :
    circleIntegral h β τ (inside (move a D) U) (F ∘ shift a) =
      circleIntegral h β (shift a τ) (inside D (fun x => U (a+x))) F := by
  unfold circleIntegral
  rw [← integral_moveDirections a D]
  simp only [Function.comp_apply,updateSample,joined_moveDirections,shift_fill,weight_move]

theorem circleZ_shift (h : i ≠ j) (β : ℝ) (a : Site) (D : Finset Site)
    (U : Record i j) (τ : SpinConfiguration N) :
    circleZ h β τ (inside (move a D) U) =
      circleZ h β (shift a τ) (inside D (fun x => U (a+x))) := by
  unfold circleZ
  rw [← integral_moveDirections a D]
  simp only [joined_moveDirections,weight_move]

theorem regenerate_shift (h : i ≠ j) (β : ℝ) (a : Site) (D : Finset Site)
    (U : Record i j) (τ : SpinConfiguration N) (hf : Continuous F) :
    regenerate h β (move a D) U τ (F ∘ shift a) =
      regenerate h β D (fun x => U (a+x)) (shift a τ) F := by
  exact congrArg₂ (· / ·) (circleIntegral_shift h β a D U τ ⟨F,hf⟩) (circleZ_shift h β a D U τ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Amplitude
end
