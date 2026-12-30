module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Act
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Arm.Product.Reset.Finite.Forecast
import Mathlib.Tactic.Ring

/-! On the independent reference, projecting onto the conditional wave
is the conditional mean in the first slot. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus

open Critical (Spacing)
open Filter
open Equator.Loop.Time.Light
open Equator.Loop.Time.Light.Wave (rest)
open Planar.Recovery.Plane
open Planar.Recovery.Plane.Arm
open Planar.Recovery.Plane.Arm.Law (root bits reference Words)
open Planar.Recovery.Plane.Arm.Product.Reset
open Planar.Recovery.Plane.Arm.Collar (predicted)
open scoped Classical

variable (a : ℕ → Spacing) {X Y : Set ℂ}

theorem ring_bits (p : Index) (X Y : Set ℂ) :
    bits a (X ∪ Y)ᶜ p = Patch.total p \ (bits a X p ∪ bits a Y p) := by
  ext k
  simp only [Law.mem_bits,Set.mem_compl_iff,Set.mem_union,Finset.mem_sdiff,Finset.mem_union]
  tauto

private theorem projection_apply (p : Index) (hz : Disjoint X (X ∪ Y)ᶜ) (x : Wave.Layer p)
    (w : Words p) :
    (((reset a X (X ∪ Y)ᶜ hz).val p) x).ofLp w =
      ∑ z : Words p, Hole.Project.entries (Patch.total p) (bits a X p)
        (Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (bits a Y p)) w z * x z := by
  have h : Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a (X ∪ Y)ᶜ p) =
      Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (bits a Y p) := by
    have h' : ∀ Z, ∀ hZ : Z ⊆ Patch.total p, Z = Patch.total p \ (bits a X p ∪ bits a Y p) →
        Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) hZ =
          Finite.v (Hole.Layer.law p) (Law.bits_le a X p) (bits a Y p) := by
      rintro Z hZ rfl
      rfl
    exact h' _ _ (ring_bits a p X Y)
  change (Matrix.toEuclideanCLM (𝕜 := ℂ) (n := Words p)
    (Hole.Project.entries (Patch.total p) (bits a X p)
      (Hole.Assembly.single (Hole.Layer.law p) (Law.bits_le a X p) (Law.bits_le a (X ∪ Y)ᶜ p))) x).ofLp w = _
  rw [h,Matrix.ofLp_toEuclideanCLM,Matrix.mulVec,dotProduct]

private theorem row_reset (p : Index) (hd : Disjoint X Y) (hz : Disjoint X (X ∪ Y)ᶜ)
    (f g : Law.FunctionSpace)
    (hg : ∀ x y : Words p, rest (bits a X p) x = rest (bits a X p) y → g p x = g p y)
    (w : Words p) :
    (((reset a X (X ∪ Y)ᶜ hz).val p)
      (Law.row f p (Law.row g p ((root a X Y hd).val p)))).ofLp w =
      (Law.row g p (Law.row (average a X Y f) p ((root a X Y hd).val p))).ofLp w := by
  let I := bits a X p
  let μ := Hole.Layer.law p
  let u := Finite.v μ (Law.bits_le a X p) (bits a Y p)
  have hr (y : Words p) : Real.sqrt (reference a X Y p y) =
      Real.sqrt (UniqueCFT.Entropy.weight μ (rest I y)) * u y :=
    Finite.sqrt_splitWeight μ (Law.bits_le a X p) (Law.bits_le a Y p)
      (Law.bits_disjoint a X Y p hd) y
  rw [projection_apply,Law.row_apply,Law.row_apply,Law.root_apply,hr,
    average,Complex.ofReal_sum,Finset.sum_mul,Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Hole.Project.entries_apply,Law.row_apply,Law.row_apply,Law.root_apply,hr]
  by_cases he : rest I w = rest I y
  · rw [ite_eq_left he,ite_eq_left he,hg w y he,he]
    simp only [Complex.ofReal_mul,Complex.ofReal_pow]
    unfold u I μ
    ring
  · rw [ite_eq_right he,ite_eq_right he,Complex.ofReal_zero,zero_mul,zero_mul,mul_zero]

theorem root_reset (V : Ultrafilter Index) (hd : Disjoint X Y) (hz : Disjoint X (X ∪ Y)ᶜ)
    (f g : Law.FunctionSpace) (hf : ∀ p w, |f p w| ≤ 1) (hg : ∀ p w, |g p w| ≤ 1)
    (hof : Law.Outside V a Y f) (hog : Law.Outside V a X g) :
    Ultra.operator V (reset a X (X ∪ Y)ᶜ hz)
        (Law.op V f hf (Law.op V g hg (Ultra.vector V (root a X Y hd)))) =
      Law.op V g hg (Law.op V (predicted a (X ∪ Y) f) (predicted_bound _ hf)
        (Ultra.vector V (root a X Y hd))) := by
  simp only [Law.op,Ultra.operator_vector]
  apply Ultra.vector_eq
  filter_upwards [hof,hog] with p hp hq
  refine PiLp.ext fun w => (row_reset a p hd hz f g hq w).trans ?_
  change (Law.row g p (Law.row (average a X Y f) p ((root a X Y hd).val p))) w =
      (Law.row g p (Law.row (predicted a (X ∪ Y) f) p ((root a X Y hd).val p))) w
  rw [Law.row_apply,Law.row_apply,Law.row_apply,Law.row_apply,Law.root_apply]
  refine congrArg (fun z : ℂ => (g p w : ℂ) * z) ?_
  rw [← Complex.ofReal_mul,← Complex.ofReal_mul,average_predicted a X Y hd f p hp w]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Physical.Calibration.Annulus
end
