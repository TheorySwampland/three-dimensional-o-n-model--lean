module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Trade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Coefficient
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Direction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Bookkeeping for polynomial moment bounds with a varying alphabet.
The radius is the only size parameter. The number of reports never
enters the constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density

open Finset
open Meet.Reading.Orbit renaming weight → stageWeight
open WordJet (Direction testNorm)
open scoped Classical

variable {I : Type*} {N : I → ℕ} {X : I → Type} [∀ i, Fintype (X i)]
    {w : ∀ i, X i → ℝ}

def Polynomial (N : I → ℕ) (f : I → ℝ) :=
  ∃ C ≥ (0:ℝ), ∃ d, ∀ i, f i ≤ C * stageWeight d (N i)

namespace Polynomial
variable {f g : I → ℝ}

theorem constant {c : ℝ} (hc : 0 ≤ c) : Polynomial N (fun _ => c) :=
  ⟨c,hc,0,fun _ => by simp [stageWeight]⟩

theorem mono (h : Polynomial N f) (hg : ∀ i, g i ≤ f i) : Polynomial N g := by
  obtain ⟨C,hC,d,h⟩ := h
  exact ⟨C,hC,d,fun i => (hg i).trans (h i)⟩

theorem add (h : Polynomial N f) (h' : Polynomial N g) :
    Polynomial N (fun i => f i + g i) := by
  obtain ⟨C,hC,d,h⟩ := h
  obtain ⟨D,hD,e,h'⟩ := h'
  refine ⟨C+D,add_nonneg hC hD,max d e,fun i => ?_⟩
  rw [add_mul]
  exact add_le_add ((h i).trans (mul_le_mul_of_nonneg_left (weight_le (le_max_left ..) _) hC))
    ((h' i).trans (mul_le_mul_of_nonneg_left (weight_le (le_max_right ..) _) hD))

theorem scale (h : Polynomial N f) {c : ℝ} (hc : 0 ≤ c) :
    Polynomial N (fun i => c * f i) := by
  obtain ⟨C,hC,d,h⟩ := h
  refine ⟨c*C,mul_nonneg hc hC,d,fun i => ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (h i) hc

theorem sum {J : Type*} {s : Finset J} {F : J → I → ℝ} (h : ∀ j ∈ s, Polynomial N (F j)) :
    Polynomial N (fun i => ∑ j ∈ s, F j i) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty]; exact constant le_rfl
  | @insert j s hj ih =>
    simp only [sum_insert hj]
    exact (h j (mem_insert_self ..)).add (ih fun i hi => h i (mem_insert_of_mem hi))

end Polynomial

def Moments (N : I → ℕ) (w : ∀ i, X i → ℝ) (f : ∀ i, X i → ℝ) :=
  ∀ p : ℕ, Polynomial N (fun i => ∑ x, w i x * |f i x|^p)

namespace Moments
variable {f g : ∀ i, X i → ℝ} (hw : ∀ i x, 0 ≤ w i x)
include hw

theorem mono (h : Moments N w f) (hg : ∀ i x, |g i x| ≤ |f i x|) :
    Moments N w g := fun p => (h p).mono fun i => sum_le_sum fun x _ =>
  mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (hg i x) _) (hw i x)

theorem mul (h : Moments N w f) (h' : Moments N w g) :
    Moments N w (fun i x => f i x * g i x) := by
  intro p
  refine ((h (p*2)).add (h' (p*2))).mono fun i => ?_
  rw [← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add,abs_mul,mul_pow,pow_mul,pow_mul]
  refine mul_le_mul_of_nonneg_left ?_ (hw i x)
  have h₀ : 0 ≤ |f i x|^p * |g i x|^p := by positivity
  nlinarith only [h₀,sq_nonneg (|f i x|^p - |g i x|^p)]

theorem add (h : Moments N w f) (h' : Moments N w g) :
    Moments N w (fun i x => |f i x| + |g i x|) := by
  intro p
  refine (((h p).add (h' p)).scale (pow_nonneg zero_le_two p)).mono fun i => ?_
  rw [← sum_add_distrib,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [← mul_add,mul_left_comm,abs_of_nonneg (add_nonneg (abs_nonneg _) (abs_nonneg _))]
  refine mul_le_mul_of_nonneg_left ?_ (hw i x)
  rcases le_total |f i x| |g i x| with he | he
  · refine (pow_le_pow_left₀ (by positivity) (add_le_add he le_rfl) p).trans ?_
    rw [← two_mul,mul_pow]
    exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by positivity)
  refine (pow_le_pow_left₀ (by positivity) (add_le_add le_rfl he) p).trans ?_
  rw [← two_mul,mul_pow]
  exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (by positivity)) (by positivity)
end Moments

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density
end
