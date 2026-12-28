module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double.Diagonal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Passage
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A shell at a susceptibility peak. The scale factors of the
dipole and of the one-spin costs cancel exactly. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge
open Thermal.Length Thermal.Length.Arrival Thermal.Length.Weak
open Thermal.Ring (identify)
open Thermal.Ring.Patch (oneRoot fixed)
open Current.Twist.Row.Jump (four_formula)
open Filter
open Thermal.Length.Weak.Exterior (arm arm_pos rim DipoleFloor signal)
open Thermal.Ring (patches)
open Thermal.Ring.Lattice.Certificate (echo)
open Stress.Fixed.Construction.WallGate (ExteriorPin)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open NonGaussian.Qualification (amplitude)

variable {K L s M : ℕ} {P D b c β : ℝ}

theorem shell (hp : ExteriorPin P) (hP : 0 ≤ P) (hβ : β ∈ Set.Ioc 0 betaChi)
    (hK : 32 ≤ K) (hL : 1 ≤ L) (hl : L ≤ K) (hs : 1 ≤ s)
    (hM : K*(8*s) ≤ M) (hD : 0 < D) (hb : 0 < b) (hc : 0 < c)
    (x v : ↥(box M)) (hx : x.val ∈ box (2*(8*s))) (hv : v.val ∈ box (2*(8*s)))
    (he : ∀ n : Normal, ∀ k : ℤ, k.natAbs = 21*(8*s) →
      P * echo (XY.freeState β) n k (signal x.val v.val) ≤ (D*b*level β s)^2)
    (hfloor : DipoleFloor β M L s P hβ.1.le x v)
    (hprice : c * level β s ^ 2 ≤ response (freeGraph hβ.1.le (box M)) 1 x v) :
    diagonal (freeGraph hβ.1.le (box M)) (rim hM) x ≤ (4*patches K*D*arm P/c)*b := by
  let g := freeGraph hβ.1.le (box M)
  have ha := arm_pos hP
  have hr : 1 ≤ 8*s := by omega
  have hw := level_pos hβ hs
  have ht : L*s ≤ K*(8*s) := (Nat.mul_le_mul_right s hl).trans
    (Nat.mul_le_mul_left _ (by omega))
  have h₀ := Exterior.small hp hP hβ hK hr hM
    (one_le_mul_of_one_le_of_one_le hL hs) ht x v hx hv hfloor.2
  have h₁ := Exterior.finite_shell hp hβ hK hr hM x v hx hv
    (by positivity : 0 ≤ D*b*level β s) he hfloor.1 h₀
  have h₂ := Exterior.rim_upper hp hP hβ hK hr hM hs
    ((Nat.le_mul_of_pos_left _ hL).trans ht) x hx
  have hk : 0 < patches K := by unfold patches; positivity
  apply le_of_mul_le_mul_right _ (mul_pos hc (pow_pos hw 2))
  refine (mul_le_mul_of_nonneg_left hprice (diagonal_nonneg g (rim hM) x)).trans
    ((comparison g (rim hM) x v).trans ?_)
  refine (mul_le_mul_of_nonneg_left (mul_le_mul h₁ h₂ (fixed_nonneg ..)
    (by positivity)) zero_le_two).trans_eq ?_
  field_simp
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Wired.Double
end
