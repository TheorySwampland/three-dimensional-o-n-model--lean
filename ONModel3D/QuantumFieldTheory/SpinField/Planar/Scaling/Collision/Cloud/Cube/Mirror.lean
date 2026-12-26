module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud.Cube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Mirror.Position

/-! Reflection preserves the probability of a lattice window. To count
sites near any given target, reflect the target back into the coordinates
of the original cube. No rounding error occurs in this comparison. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud

open Filter QFTInfra.Foundation
open Replica.Free (Dose mirrorDose mirrorDose_apply mirrorDose_support)
open NonGaussian.Harmonic.Spatial (point)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open Collision.Ring (Wall)

theorem sum_mirrorDose (i : Fin 3) (k : ℤ) (v : Dose) (F : Site → ℝ) :
    sum (mirrorDose i k v) F = sum v (fun x => F (axisReflection i k x)) := by
  have hi : Function.Involutive (axisReflection i k) := fun _ => by simp [axisReflection]
  rw [sum,sum,mirrorDose_support,Finset.sum_image hi.injective.injOn]
  exact Finset.sum_congr rfl fun x _ => by rw [mirrorDose_apply,hi x]

theorem Prob.mirror {v : Dose} (h : Prob v) (i : Fin 3) (k : ℤ) :
    Prob (mirrorDose i k v) := by
  refine ⟨fun x => ?_,(sum_mirrorDose i k v _).trans h.2⟩
  rw [mirrorDose_apply]
  exact h.1 (axisReflection i k x)

variable {r δ : ℝ}

theorem cube_flip (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : Wall) (x : Point 2) (y : Site),
      sum (cube n x r)
        (fun i => if δ ≤ dist (point n (w.flip n i)) (point n y) then 0 else 1) ≤
          125 * δ ^ 3 / r ^ 3 := by
  filter_upwards [cube_small hr hδ] with n hn w x y
  have he (i : Site) :
      dist (point n (w.flip n i)) (point n y) = dist (point n i) (point n (w.flip n y)) := by
    rw [← w.dist_flip n i (w.flip n y),w.flip_flip]
  simp_rw [he]
  exact hn x (w.flip n y)

theorem cube_mirror (hr : 0 < r) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ (w : Wall) (x : Point 2) (y : Site),
      sum (mirrorDose w.axis (w.height n) (cube n x r))
        (fun i => if δ ≤ dist (point n i) (point n y) then 0 else 1) ≤
          125 * δ ^ 3 / r ^ 3 := by
  filter_upwards [cube_flip hr hδ] with n hn w x y
  rw [sum_mirrorDose]
  exact hn w x y

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Cloud
