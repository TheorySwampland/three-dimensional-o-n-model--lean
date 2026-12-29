module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Signed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Cone.Position.Rounding
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position

open Filter MeasureTheory StatisticalMechanics UniqueCFT.Entropy
open NonGaussian (betaChi)
open Scaling.Equator.Loop.Time

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)

/-- The even lattice displacement corresponding to a fixed physical displacement. -/
def offset (t : ℕ → ℝ) (y : ℂ) : ℕ → Sweep.Site := (2 : ℕ) • halfSteps t y

/-- Implement a physical displacement row by row on the plane ultraproduct. -/
def displacement (U : Ultrafilter ℕ) (t : ℕ → ℝ) (y : ℂ) :
    Ray.Ambient ν U →L[ℂ] Ray.Ambient ν U :=
  motion hν U (offset t y)

theorem displacement_bound {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) (y : ℂ) {s : ℝ} (hs : 0 < s) :
    ‖(1-displacement hν U t y)*Ray.smooth hν U (Light.Plane.count t s)‖ ≤ 1048576 * ‖y‖ / s :=
  motion_lipschitz hν ht hs (norm_nonneg y) (.of_forall fun n i => halfSteps_bound t y n i)

theorem displacement_norm (U : Ultrafilter ℕ) (t : ℕ → ℝ) (y : ℂ) :
    ‖displacement hν U t y‖ ≤ 1 :=
  motion_norm hν U (offset t y)

theorem displacement_zero (U : Ultrafilter ℕ) (t : ℕ → ℝ) :
    displacement hν U t 0 = 1 := by
  have hz : halfSteps t 0 = 0 := by
    funext n i
    have h := halfSteps_bound t 0 n i
    rw [norm_zero,zero_mul] at h
    exact_mod_cast (abs_nonpos_iff.mp h)
  rw [displacement,offset,hz,smul_zero,motion_zero]

/-- The rounding defect vanishes after any fixed positive heat time. -/
theorem displacement_add_heat {U : Ultrafilter ℕ} {t : ℕ → ℝ}
    (ht : Tendsto t U atTop) (y z : ℂ) {s : ℝ} (hs : 0 < s) :
    displacement hν U t (y+z)*Ray.smooth hν U (Light.Plane.count t s) =
      displacement hν U t y * displacement hν U t z * Ray.smooth hν U (Light.Plane.count t s) := by
  let d := halfSteps t (y+z) - halfSteps t y - halfSteps t z
  let H := Ray.smooth hν U (Light.Plane.count t s)
  have hnorm : ‖(1-motion hν U ((2 : ℕ) • d))*H‖ ≤ 0 := by
    apply le_of_forall_pos_le_add
    intro ε hε
    let C := ε*s/1048576
    have hC : 0 < C := by dsimp [C]; positivity
    have hd : ∀ᶠ n in U, ∀ i, |(d n i : ℝ)| ≤ C * Real.exp (t n) := by
      simpa only [d,Pi.sub_apply] using halfSteps_add ht y z hC
    have hb := motion_lipschitz hν ht hs hC.le hd
    rw [zero_add]
    refine hb.trans_eq ?_
    dsimp only [C]
    field_simp [hs.ne']
  have he : (1-motion hν U ((2 : ℕ) • d))*H = 0 := norm_le_zero_iff.mp hnorm
  rw [sub_mul,one_mul,sub_eq_zero] at he
  have hadd : offset t (y+z) = (offset t y + offset t z) + (2 : ℕ) • d := by
    simp only [offset,d,smul_sub]
    abel
  change motion hν U (offset t (y+z))*H =
    motion hν U (offset t y) * motion hν U (offset t z) * H
  rw [hadd,motion_add hν U (offset t y + offset t z),motion_add hν U (offset t y),
    mul_assoc,← he]

theorem displacement_smooth (U : Ultrafilter ℕ) (t : ℕ → ℝ) (y : ℂ) (l : ℕ → ℕ) :
    Commute (displacement hν U t y) (Ray.smooth hν U l) :=
  motion_smooth hν U (offset t y) l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Cone.Position
end
