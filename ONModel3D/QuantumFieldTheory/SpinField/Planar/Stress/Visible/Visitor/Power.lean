module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Path

/-!
# The special conformal differential on the magnetic coordinates

The slot at the origin is held fixed. Only the external coordinates
and their primary weights enter the differential.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

variable {m : ℕ} {F : Config 2 m → ℝ} {y : Config 2 m}

def act (Δ : ℝ) (i : Fin 3) (F : Config 2 m → ℝ) (y : Config 2 m) : ℝ :=
  fderiv ℝ F y (special y i) + specialCoefficient Δ y i * F y

def power (Δ : ℝ) (i : Fin 3) (k : ℕ) (F : Config 2 m → ℝ) : Config 2 m → ℝ :=
  (act Δ i)^[k] F

@[simp] theorem power_zero (Δ : ℝ) (i : Fin 3) (F : Config 2 m → ℝ) :
    power Δ i 0 F = F := rfl

theorem power_succ (Δ : ℝ) (i : Fin 3) (k : ℕ) (F : Config 2 m → ℝ) :
    power Δ i (k+1) F = act Δ i (power Δ i k F) :=
  Function.iterate_succ_apply' _ _ _

theorem special_smooth (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : Config 2 m => special x i) := by
  unfold special
  simp only [Geometry.radius_sq, dotProduct]
  fun_prop

theorem coefficient_smooth (Δ : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun x : Config 2 m => specialCoefficient Δ x i) := by
  unfold specialCoefficient
  fun_prop

theorem act_smooth (Δ : ℝ) (i : Fin 3) (hF : ContDiffAt ℝ ∞ F y) :
    ContDiffAt ℝ ∞ (act Δ i F) y :=
  ((hF.fderiv_right (m := ∞) (by simp)).clm_apply (special_smooth i).contDiffAt).add
    ((coefficient_smooth Δ i).contDiffAt.mul hF)

theorem power_smooth (Δ : ℝ) (i : Fin 3) (k : ℕ) (hF : ContDiffAt ℝ ∞ F y) :
    ContDiffAt ℝ ∞ (power Δ i k F) y := by
  induction k with
  | zero => exact hF
  | succ k ih =>
    rw [power_succ]
    exact act_smooth Δ i ih

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
