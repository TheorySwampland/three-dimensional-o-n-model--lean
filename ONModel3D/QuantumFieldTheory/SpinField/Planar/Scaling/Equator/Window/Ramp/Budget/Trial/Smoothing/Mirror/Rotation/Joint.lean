module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Side
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation.Free
import Mathlib.Tactic.Ring

/-! Joint density after removing each of the two common signs.
The same phase may be subtracted from both patterns. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Twist
open Stress.Fixed.Construction.WallGate (region induced)
open NonGaussian (betaChi)
open Affinity (spin)
open Relay

variable {S T D E Λ : Finset Site}

theorem spin_opposite {V : Type} (x : Circle) (a : V → Circle) :
    spin (-x) a = -spin x a := by
  funext i
  simp [spin]

theorem spin_one {V : Type} (a : V → Circle) : spin 1 a = a := by
  funext i
  simp [spin]

theorem common (o : ↥Λ) (a b : ↥Λ → Circle) (x y : Circle) :
    Affinity.even (region Λ S) (region Λ T) (induced betaChi o Λ) (spin x a) (spin y b) =
      Affinity.even (region Λ S) (region Λ T) (induced betaChi o Λ) a (spin (y / x) b) := by
  have he : spin x (spin (y / x) b) = spin y b := by
    funext i
    simp only [spin, ← mul_assoc, mul_div_cancel]
  rw [← he]
  exact Affinity.even_spin _ _ _ _ _ _ _ _

theorem joint_price (hs : S ⊆ D) (ht : T ⊆ E) (hD : neighborhood D ⊆ Λ)
    (hE : neighborhood E ⊆ Λ) (hd : Disjoint (neighborhood D) E) (h : S ⊆ Λ) (k : T ⊆ Λ)
    (o : ↥Λ) (a b : ↥Λ → Circle) (x y : Circle) :
    price (XY.freeLaw betaChi Λ) (side h D a) (side k E b) x y =
      Affinity.even (region Λ S) (region Λ T) (induced betaChi o Λ) a (spin (y / x) b) /
        (∫ z, induced betaChi o Λ z ∂XY.product ↥Λ) := by
  let m := (XY.freeLaw betaChi Λ).toMeasure
  let p (u v : Circle) (σ) := leg h D a u σ * leg k E b v σ
  have hi (u v) : Integrable (p u v) m :=
    ((continuous_leg h D a u).mul (continuous_leg k E b v)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hv (u v) : (∫ σ, p u v σ ∂m) =
      joint (region Λ S) (region Λ T) (induced betaChi o Λ) (spin u a) (spin v b) /
        (∫ z, induced betaChi o Λ z ∂XY.product ↥Λ) :=
    (joint_eq hs ht hD hE hd h k o _ _).symm
  have hj (u) : Integrable (fun σ => p u y σ + p u (-y) σ) m :=
    (hi _ _).add (hi _ _)
  calc
    _ = ∫ σ, ((p x y σ + p x (-y) σ) + (p (-x) y σ + p (-x) (-y) σ)) / 4 ∂m := by
      refine integral_congr_ae (.of_forall fun σ => ?_)
      dsimp only [side, p]
      ring
    _ = _ := by
      rw [integral_div, integral_add (hj x) (hj (-x)), integral_add (hi x y) (hi x (-y)),
        integral_add (hi (-x) y) (hi (-x) (-y)), hv, hv, hv, hv, ← common o a b x y,
        Affinity.even_eq, spin_opposite, spin_opposite, induced, Affinity.joint_neg,
        Affinity.joint_neg_left]
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Smoothing.Mirror.Rotation
end
