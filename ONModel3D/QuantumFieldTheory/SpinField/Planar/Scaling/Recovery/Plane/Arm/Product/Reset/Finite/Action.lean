module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Region.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Law.Root
import Mathlib.Tactic.Ring

/-! The clipped finite reset acts on the split-law root by conditional
averaging, with a shrink factor on each side. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset

open Critical (Spacing)
open Finset Matrix
open Scaling.Equator.Loop.Time.Light
open Scaling.Equator.Loop.Time.Light.Wave (rest)
open scoped Classical

def shrink (a : ℕ → Spacing) (X Z Y : Set ℂ) : Law.FunctionSpace :=
  fun p w => Finite.factor (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p) (Law.bits a Y p) w

def average (a : ℕ → Spacing) (X Y : Set ℂ) (f : Law.FunctionSpace) : Law.FunctionSpace :=
  fun p x => ∑ y : Law.Words p, if rest (Law.bits a X p) x = rest (Law.bits a X p) y then
    (Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits a Y p) y)^2 * f p y else 0

theorem shrink_bound (a : ℕ → Spacing) (X Z Y : Set ℂ) (p : Index) (w : Law.Words p) :
    |shrink a X Z Y p w| ≤ 1 := by
  have h := Finite.factor_mem (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a Z p)
    (Law.bits a Y p) w
  exact (abs_of_nonneg h.1).trans_le h.2

theorem average_bound (a : ℕ → Spacing) (X Y : Set ℂ) (f : Law.FunctionSpace)
    (hf : ∀ p w, |f p w| ≤ 1) (p : Index) (x : Law.Words p) : |average a X Y f p x| ≤ 1 := by
  let I := Law.bits a X p
  let J := Law.bits a Y p
  let W := Patch.total p \ (I ∪ J)
  let v := Finite.v (Hole.Layer.law p) (Law.bits_le a X p) J
  have hd : Disjoint I W := disjoint_left.mpr fun k hk hW =>
    (mem_sdiff.mp hW).2 (mem_union_left _ hk)
  have hn : Hole.Project.FiberNormalized (rest I) v :=
    Hole.Assembly.single_normal (Hole.Layer.law p) (Law.bits_le a X p)
      (sdiff_subset : W ⊆ Patch.total p) hd
  change |∑ y : Law.Words p, if rest I x = rest I y then v y ^ 2 * f p y else 0| ≤ 1
  calc
    _ ≤ ∑ y : Law.Words p, |if rest I x = rest I y then v y ^ 2 * f p y else 0| :=
      abs_sum_le_sum_abs _ _
    _ ≤ ∑ y : Law.Words p, if rest I x = rest I y then v y ^ 2 else 0 := by
      refine sum_le_sum fun y _ => ?_
      by_cases he : rest I x = rest I y
      · rw [ite_eq_left he, ite_eq_left he, abs_mul, abs_of_nonneg (sq_nonneg _)]
        simpa only [mul_one] using mul_le_mul_of_nonneg_left (hf p y) (sq_nonneg (v y))
      · simp [he]
    _ = 1 := by simpa only [eq_comm] using hn (rest I x)

theorem row_weighted (a : ℕ → Spacing) (X Z Y : Set ℂ) (hd : Disjoint X Y) (hz : Disjoint X Z)
    (p : Index) (f g : Law.FunctionSpace)
    (hg : ∀ x y : Law.Words p, rest (Law.bits a X p) x = rest (Law.bits a X p) y → g p x = g p y)
    (w : Law.Words p) :
    ((Law.row (clip a X Z Y) p * (reset a X Z hz).val p * Law.row (clip a X Z Y) p)
      (Law.row f p (Law.row g p ((Law.root a X Y hd).val p)))) w =
      (Law.row (shrink a X Z Y) p
        (Law.row g p (Law.row (average a X Y (fun p x => shrink a X Z Y p x * f p x)) p
          ((Law.root a X Y hd).val p)))) w := by
  let I := Law.bits a X p
  let J := Law.bits a Y p
  let μ := Hole.Layer.law p
  let v := Finite.v μ (Law.bits_le a X p) J
  let E := Hole.Project.entries (Patch.total p) I (Finite.u μ (Law.bits_le a X p) (Law.bits_le a Z p))
  let P := (reset a X Z hz).val p
  have hD (b : Law.FunctionSpace) (x : Wave.Layer p) (y : Law.Words p) :
      (Law.row b p x) y = (b p y : ℂ) * x y := Law.row_apply b p x y
  have hP (x : Wave.Layer p) (y : Law.Words p) :
      (P x) y = ∑ z : Law.Words p, E y z * x z := by
    change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Law.Words p) E x).ofLp y = _
    rw [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct]
  have hrow := Finite.row_identity μ (Law.bits_le a X p) (Law.bits_le a Y p)
    (Law.bits_le a Z p) (Law.bits_disjoint a X Y p hd) (fun y => (f p y : ℂ) * (g p y : ℂ)) w
  have hsum :
      (∑ y : Law.Words p, if rest I w = rest I y then
        ((v y ^ 2 : ℝ) : ℂ) * (shrink a X Z Y p y : ℂ) * ((f p y : ℂ) * (g p y : ℂ))
        else 0) =
      (g p w : ℂ) * (average a X Y (fun p x => shrink a X Z Y p x * f p x) p w : ℂ) := by
    rw [average, Complex.ofReal_sum, Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    by_cases he : rest I w = rest I y
    · rw [ite_eq_left he, ite_eq_left he, ← hg w y he]
      simp only [Complex.ofReal_mul, Complex.ofReal_pow]
      ring
    · simp [I, he]
  refine Eq.trans ?_ (hrow.trans ?_)
  · change (Law.row (clip a X Z Y) p
        (P (Law.row (clip a X Z Y) p (Law.row f p (Law.row g p ((Law.root a X Y hd).val p)))))) w = _
    rw [hD, hP, Finset.mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [hD, hD, hD, Law.root_apply]
    simp only [clip, Law.reference, Hole.Layer.law, E, I, μ]
    ring
  · rw [hD, hD, hD, Law.root_apply]
    refine (congrArg (fun s : ℂ => (Real.sqrt (Law.splitWeight μ I J w) : ℂ) *
      (shrink a X Z Y p w : ℂ) * s) hsum).trans ?_
    simp only [Law.reference, Hole.Layer.law, I, J, μ]
    ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Arm.Product.Reset
end
