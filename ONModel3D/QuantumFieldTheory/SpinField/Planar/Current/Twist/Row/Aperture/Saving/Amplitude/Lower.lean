module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Cut.Sector

/-! Restore the two terminal assignments on each remaining table.
Nonnegativity allows us to retain either prescribed assignment,
including when the two terminals coincide. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude

open NonGaussian Bridge Bridge.Chain MeasureTheory
open scoped ENNReal Classical

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Bridge.Graph I E) {p q r s : I → ℝ} {F G : Reading I} {u v : List I}
variable {D H : I → Prop} {T : Test I} {x y : I} {U V : I × I}

theorem tail_read (a b : I × I) (j : List I) (hp : 0 ≤ p) :
    tail g a b p j ≤ read g p (pair a) (pair b) := by
  refine (tail_le g a b p j).trans ?_
  have h₀ (u : List I) : Unmet u [] := by simp [Unmet]
  simp only [tail,h₀,ite_true]
  exact Cut.pair_le g a.1 a.2 b.1 b.2 hp

theorem lower (hT : Local D T) :
    clear g D H T x y U V ≤ common g D H T x y U V := by
  refine (joint g hT).trans ?_
  unfold common screened
  apply inner_mono g
  intro z w _ _ p hp q hq
  apply two_mono g (hp.mul hq).1
  intro z' _ _ _ s hs
  split
  · exact mul_le_mul' (tail_read g z' U [] hs.1) (tail_read g w V [] hs.1)
  exact le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Aperture.Saving.Amplitude
end
