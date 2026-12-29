module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Leibniz.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Wick
import IsingI.OrderedTests
import Mathlib.Tactic.FinCases

/-! The imaginary times start at a positive distance from zero.
Each consecutive gap retains half of its depth throughout the strip. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered

open Set Complex QFTInfra.Foundation QFTInfra.Foundation.Tube
open QFTInfra.WightmanAxiom QFTInfra.OsterwalderSchraderAxiom QFTInfra.WickRotationReconstruction

variable {n : ℕ} {X : Config 2 n} {ε : ℝ} {z : ℂ}

def domain (X : Config 2 n) (ε : ℝ) : Set ℂ :=
  {z | ∀ i, |z.re * X i 0| < ε/4}

theorem domain_open (X : Config 2 n) (ε : ℝ) : IsOpen (domain X ε) := by
  rw [domain,Set.ofPred_forall]
  exact isOpen_iInter_of_finite fun i =>
    isOpen_lt (continuous_re.mul continuous_const).abs continuous_const

theorem domain_zero (X : Config 2 n) (he : 0 < ε) : 0 ∈ domain X ε :=
  fun i => by simpa using (show 0 < ε/4 by positivity)

theorem domain_end (X : Config 2 n) (he : 0 < ε) : -I ∈ domain X ε :=
  fun i => by simpa using (show 0 < ε/4 by positivity)

theorem domain_convex (X : Config 2 n) (ε : ℝ) : Convex ℝ (domain X ε) := by
  intro u hu v hv a b ha hb hab i
  have ht : a * |u.re * X i 0| + b * |v.re * X i 0| < ε/4 := by
    rcases ha.eq_or_lt with he | he
    · have hb' : b = 1 := by linarith only [he,hab]
      rw [← he,hb',zero_mul,zero_add,one_mul]
      exact hv i
    have hi := add_lt_add_of_lt_of_le (mul_lt_mul_of_pos_left (hu i) he)
      (mul_le_mul_of_nonneg_left (hv i).le hb)
    rwa [← add_mul,hab,one_mul] at hi
  simp only [add_re,real_smul,mul_re,ofReal_re,ofReal_im,zero_mul,sub_zero,
    add_mul,mul_assoc]
  refine (abs_add_le _ _).trans_lt ?_
  simpa only [abs_mul,abs_of_nonneg ha,abs_of_nonneg hb] using ht

def slice (X : Config 2 n) (ε t : ℝ) : Config 2 n :=
  fun i j => if j = 0 then ε * ((i.val:ℝ)+1) + t * X i 0 else X i j

def path (X : Config 2 n) (ε : ℝ) (z : ℂ) : ComplexConfig 2 n :=
  fun i j => if j = 0 then I * ((ε : ℂ) * ((i.val:ℂ)+1) + z * X i 0) else X i j

theorem separated (he : 0 < ε) (hz : z ∈ domain X ε) (i j : Fin n) (hij : i < j) :
    ε/2 < slice X ε z.re j 0 - slice X ε z.re i 0 := by
  have hi : (i.val:ℝ)+1 ≤ j.val := by exact_mod_cast (show i.val+1 ≤ j.val from hij)
  simp only [slice,ite_true]
  linarith only [(abs_lt.mp (hz i)).2,(abs_lt.mp (hz j)).1,
    mul_le_mul_of_nonneg_left hi he.le]

theorem ordered (he : 0 < ε) (hz : z ∈ domain X ε) :
    slice X ε z.re ∈ orderedPositiveTimeRegion 2 n := by
  intro i
  refine ⟨?_,fun j hij => sub_pos.mp ((half_pos he).trans (separated he hz i j hij))⟩
  simp only [slice,ite_true]
  linarith only [he,(abs_lt.mp (hz i)).1,mul_nonneg he.le (Nat.cast_nonneg (α := ℝ) i.val)]

theorem path_real (X : Config 2 n) (ε t : ℝ) :
    path X ε t = wickRotate (slice X ε t) := by
  funext i j
  by_cases hj : j = 0 <;> simp [path,slice,hj,wickRotate]

theorem path_end (X : Config 2 n) (ε : ℝ) :
    path X ε (-I) = approach X (steps n) ε := by
  funext i j
  by_cases hj : j = 0
  · simp only [hj,path,ite_true,approach,mul_add,neg_mul,mul_neg,← mul_assoc,
      I_mul_I,neg_neg,one_mul,steps,Pi.smul_apply,smul_eq_mul]
    simp [UniqueCFT.Diamond.time]
    ring
  fin_cases j <;> simp_all [path,approach,steps,UniqueCFT.Diamond.time]

theorem path_forward (he : 0 < ε) (hz : z ∈ domain X ε) : path X ε z ∈ forwardTube 2 n := by
  have heq : (fun i j => (path X ε z i j).im) =
      fun i j => (wickRotate (slice X ε z.re) i j).im := by
    funext i j
    by_cases hj : j = 0 <;> simp [path,wickRotate,slice,hj]
  change ForwardDirection (fun i j => (path X ε z i j).im)
  rw [heq]
  exact IsingI.wickRotate_mem_forwardTube (ordered he hz)

theorem forward (n : ℕ) : ForwardDirection (steps n) := by
  have h := path_forward (X := (0:Config 2 n)) one_pos (domain_end _ one_pos)
  rw [path_end] at h
  change ForwardDirection (fun i j => (approach _ _ _ i j).im) at h
  simpa [approach] using h

theorem path_diff (X : Config 2 n) (ε : ℝ) : Differentiable ℂ (path X ε) := by
  apply differentiable_pi.mpr
  intro i
  apply differentiable_pi.mpr
  intro j
  by_cases hj : j = 0 <;> simp only [path,hj,ite_true,ite_false] <;> fun_prop

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Ordered
end
