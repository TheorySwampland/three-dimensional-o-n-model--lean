module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Copy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root.Atom
import Mathlib.Tactic.FieldSimp

/-! A selected departure restores its bond weight and moves the
active real leg to the other end of the bond. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root

open MeasureTheory NonGaussian Colour
open NonGaussian.Bridge (Graph)
open NonGaussian.Bridge.Chain
open StatisticalMechanics.PhaseDiagram.XY.Current (Arrow)
open scoped ENNReal Classical

private theorem recover {J : Type} [Fintype J] (A B : J → ℝ) (x : J) {a b : ℝ}
    (he : a * A x = b * B x) (hu : ∀ y, y ≠ x → A y = B y) :
    a * (∏ y, A y) = b * (∏ y, B y) := by
  rw [← Finset.mul_prod_erase _ A (Finset.mem_univ x),
    ← Finset.mul_prod_erase _ B (Finset.mem_univ x),← mul_assoc,he,← mul_assoc]
  exact congrArg (_ * ·) (Finset.prod_congr rfl fun i hi => hu i (Finset.mem_erase.mp hi).1)

variable {I E : Type} [Fintype E] (g : Graph I E) (n : Config E) (c : Fin 2)

theorem coeff_bump (e : E) :
    (bump c e n c e : ℝ) * coeff g (bump c e n) = g.coupling e * coeff g n := by
  unfold coeff
  refine recover _ _ c ?_ (fun i hi => by rw [bump_outer c e n hi])
  refine recover _ _ e ?_ (fun f hf => by rw [bump_inner c e n hf])
  rw [bump_same,Nat.factorial_succ,Nat.cast_mul,pow_succ]
  field_simp

variable [Fintype I] [DecidableEq I]

theorem release_bump (x : I) (u : Arrow E) (p : I → ℝ) :
    (bump c u.1 n c u.1 : ℝ≥0∞) * release g (bump c u.1 n) c x (g.tail u) p =
      ENNReal.ofReal (g.coupling u.1) * leg g n c x (g.head u) p := by
  have he : (fun i => base g (bump c u.1 n) c x i - if g.tail u = i then 1 else 0) =
      (fun i => base g n c x i + if g.head u = i then 1 else 0) := by
    funext i
    simp only [base,degree_arrow]
    omega
  rw [release,leg,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (g.nonneg _),he,value,value,bump_opp,
    ← mul_assoc,coeff_bump,← mul_assoc]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Root
