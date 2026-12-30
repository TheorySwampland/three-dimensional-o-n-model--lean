module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset.Region.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Law
import Mathlib.Tactic.Ring

/-! The clipped finite reset acts on the split-law root by conditional
averaging, with a shrink factor on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset

open Planar.Recovery.Plane
open Equator.Plane (data)
open Planar.Recovery.Plane.Arm.Product.Reset.Finite (factor factor_mem u v row_identity)

open Critical (Spacing)
open Finset Matrix
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open scoped Classical

variable (β : ℕ → Length.Band)

def shrink (a : ℕ → Spacing) (X Z Y : Set ℂ) : Law.FunctionSpace :=
  fun p w => factor (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits a Y p) w

def average (a : ℕ → Spacing) (X Y : Set ℂ) (f : Law.FunctionSpace) : Law.FunctionSpace :=
  fun p x => ∑ y : Law.Words p, if rest (Law.bits a X p) x = rest (Law.bits a X p) y then
    (v (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits a Y p) y)^2 * f p y else 0

theorem shrink_bound (a : ℕ → Spacing) (X Z Y : Set ℂ) (p : Index) (w : Law.Words p) :
    |shrink β a X Z Y p w| ≤ 1 := by
  have h := factor_mem (data (Surface.sample (β p.1) p.2.1)) (Law.bits_le a X p) (Law.bits_le a Z p)
    (Law.bits a Y p) w
  exact (abs_of_nonneg h.1).trans_le h.2

theorem row_weighted (a : ℕ → Spacing) (X Z Y : Set ℂ) (hd : Disjoint X Y) (hz : Disjoint X Z)
    (p : Index) (f g : Law.FunctionSpace)
    (hg : ∀ x y : Law.Words p, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g p x = g p y)
    (w : Law.Words p) :
    ((Law.row (clip β a X Z Y) p * (reset β a X Z hz).val p * Law.row (clip β a X Z Y) p)
      (Law.row f p (Law.row g p ((Law.root β a X Y hd).val p)))) w =
      (Law.row (shrink β a X Z Y) p
        (Law.row g p (Law.row (average β a X Y (fun p x => shrink β a X Z Y p x * f p x)) p
          ((Law.root β a X Y hd).val p)))) w := by
  let I := Law.bits a X p
  let J := Law.bits a Y p
  let μ := data (Surface.sample (β p.1) p.2.1)
  let amp := v μ (Law.bits_le a X p) J
  let E := Hole.Project.entries (Patch.total p) I (u μ (Law.bits_le a X p) (Law.bits_le a Z p))
  let P := (reset β a X Z hz).val p
  have hD (b : Law.FunctionSpace) (x : Wave.Layer p) (y : Law.Words p) :
      (Law.row b p x) y = (b p y : ℂ) * x y := Law.row_apply b p x y
  have hP (x : Wave.Layer p) (y : Law.Words p) :
      (P x) y = ∑ z : Law.Words p, E y z * x z := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Law.Words p) E x).ofLp y = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hrow := row_identity μ (Law.bits_le a X p) (Law.bits_le a Y p)
    (Law.bits_le a Z p) (Law.bits_disjoint a X Y p hd) (fun y => (f p y : ℂ) * (g p y : ℂ)) w
  have hsum :
      (∑ y : Law.Words p, if rest I w = rest I y then
        ((amp y ^ 2 : ℝ) : ℂ) * (shrink β a X Z Y p y : ℂ) * ((f p y : ℂ) * (g p y : ℂ))
        else 0) =
      (g p w : ℂ) * (average β a X Y (fun p x => shrink β a X Z Y p x * f p x) p w : ℂ) := by
    rw [average, Complex.ofReal_sum, Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : rest I w = rest I y
    · rw [ite_eq_left he, ite_eq_left he, ← hg w y he]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · simp [I, he]
  refine Eq.trans ?_ (hrow.trans ?_)
  · change (Law.row (clip β a X Z Y) p
        (P (Law.row (clip β a X Z Y) p (Law.row f p (Law.row g p ((Law.root β a X Y hd).val p)))))) w = _
    rw [hD, hP, Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hD, hD, hD, Law.root_apply]
    simp only [clip, Law.reference, E, I, μ]
    ring
  · rw [hD, hD, hD, Law.root_apply]
    refine (congrArg (fun s : ℂ => (Real.sqrt (Law.splitWeight μ I J w) : ℂ) *
      (shrink β a X Z Y p w : ℂ) * s) hsum).trans ?_
    simp only [Law.reference, I, J, μ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Arm.Product.Reset
end
