module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary.Wave
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Wick
import IsingI.OrderedTests
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A single complex slice suffices at each pair of real points. Its
real segment is an ordered Euclidean pair and the point -i is the
prescribed tube approach with delays ε and 2ε. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary

open Critical Filter Set Complex QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom QFTInfra.WickRotationReconstruction QFTInfra.OsterwalderSchraderAxiom
open Projection.Inversion (plane)
open scoped Topology

variable {X : Config 2 2} {ε t : ℝ} {z : ℂ}

def direction : Config 2 2 :=
  ![Pi.single 0 (1 : ℝ), Pi.single 0 (2 : ℝ)]

private theorem chamber (X : Config 2 2) (ha : 0 < X 0 0) (hb : X 0 0 < X 1 0) :
    X ∈ orderedPositiveTimeRegion 2 2 := by
  intro i
  fin_cases i
  · refine ⟨ha, fun j hj => ?_⟩
    fin_cases j
    · exact False.elim (lt_irrefl _ hj)
    exact hb
  exact ⟨ha.trans hb, fun j hj => by change (1 : Fin 2) < j at hj; omega⟩

theorem direction_forward : ForwardDirection direction := by
  have he : (fun i j => (wickRotate direction i j).im) = direction := by
    funext i j
    by_cases hj : j = 0
    · simp [wickRotate, hj]
    fin_cases i <;> simp [wickRotate, direction, hj]
  have h := IsingI.wickRotate_mem_forwardTube
    (chamber direction (by simp [direction]) (by simp [direction]))
  change ForwardDirection (fun i j => (wickRotate direction i j).im) at h
  rwa [he] at h

def domain (X : Config 2 2) (ε : ℝ) : Set ℂ :=
  {z | 0 < ε + z.re * X 0 0 ∧ 0 < ε + z.re * (X 1 0 - X 0 0)}

theorem domain_open (X : Config 2 2) (ε : ℝ) : IsOpen (domain X ε) :=
  (isOpen_lt continuous_const (continuous_const.add (continuous_re.mul continuous_const))).inter
    (isOpen_lt continuous_const (continuous_const.add (continuous_re.mul continuous_const)))

theorem domain_zero (X : Config 2 2) (he : 0 < ε) : 0 ∈ domain X ε := by simp [domain, he]
theorem domain_end (X : Config 2 2) (he : 0 < ε) : -I ∈ domain X ε := by simp [domain, he]

theorem domain_convex (X : Config 2 2) (ε : ℝ) : Convex ℝ (domain X ε) := by
  intro u hu v hv a b ha hb hab
  have hi (d : ℝ) (h : 0 < ε + u.re * d) (k : 0 < ε + v.re * d) :
      0 < ε + (a • u + b • v).re * d := by
    have hpos : 0 < a * (ε + u.re * d) + b * (ε + v.re * d) := by
      rcases ha.eq_or_lt with he | he
      · have h₁ : b = 1 := by linarith only [he, hab]
        rwa [← he, h₁, zero_mul, zero_add, one_mul]
      exact add_pos_of_pos_of_nonneg (mul_pos he h) (mul_nonneg hb k.le)
    simp only [add_re, real_smul, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero]
    linarith only [hpos, congrArg (ε * ·) hab]
  exact ⟨hi _ hu.1 hv.1, hi _ hu.2 hv.2⟩

def slice (X : Config 2 2) (ε t : ℝ) : Config 2 2 :=
  fun i j => if j = 0 then ε * direction i 0 + t * X i 0 else X i j

def path (X : Config 2 2) (ε : ℝ) (z : ℂ) : ComplexConfig 2 2 :=
  fun i j => if j = 0 then I * ((ε : ℂ) * direction i 0 + z * X i 0) else X i j

theorem slice_ordered (h : z ∈ domain X ε) :
    slice X ε z.re ∈ orderedPositiveTimeRegion 2 2 := by
  apply chamber
  · simpa [slice, direction] using h.1
  · simp [slice, direction]
    linarith only [h.2]

theorem path_wick (X : Config 2 2) (ε t : ℝ) :
    path X ε t = wickRotate (slice X ε t) := by
  funext i j
  by_cases hj : j = 0 <;> simp [path, wickRotate, slice, hj]

theorem path_end (X : Config 2 2) (ε : ℝ) :
    path X ε (-I) = approach X direction ε := by
  funext i j
  by_cases hj : j = 0
  · simp only [hj, path, ite_true, approach, mul_add, neg_mul, mul_neg, ← mul_assoc,
      I_mul_I, neg_neg, one_mul]
    ring
  fin_cases i <;> simp [path, hj, approach, direction]

theorem path_forward (h : z ∈ domain X ε) : path X ε z ∈ forwardTube 2 2 := by
  have he : (fun i j => (path X ε z i j).im) =
      fun i j => (wickRotate (slice X ε z.re) i j).im := by
    funext i j
    by_cases hj : j = 0 <;> simp [path, wickRotate, slice, hj]
  change ForwardDirection (fun i j => (path X ε z i j).im)
  rw [he]
  exact IsingI.wickRotate_mem_forwardTube (slice_ordered h)

theorem path_diff (X : Config 2 2) (ε : ℝ) : Differentiable ℂ (path X ε) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  by_cases hj : j = 0 <;> simp only [path, hj, ite_true, ite_false] <;> fun_prop

theorem slice_power (X : Config 2 2) (ε t Δ : ℝ) :
    Collision.powerKernel Δ (slice X ε t 0) (slice X ε t 1) =
      ((ε + t * (X 1 0 - X 0 0)) ^ 2 + ‖plane (X 0 - X 1)‖ ^ 2) ^ (-Δ) := by
  let v := slice X ε t 0 - slice X ε t 1
  have he : Interaction.radius v ^ 2 =
      (ε + t * (X 1 0 - X 0 0)) ^ 2 + ‖plane (X 0 - X 1)‖ ^ 2 := by
    rw [Interaction.radius, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp [v, slice, direction, plane, Fin.sum_univ_succ, Real.norm_eq_abs]
    ring
  rw [← he, ← Real.rpow_natCast_mul (by unfold Interaction.radius; positivity)]
  simp [Collision.powerKernel, v]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Boundary
end
