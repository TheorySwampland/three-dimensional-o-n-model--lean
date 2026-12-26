module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise.Project

/-! Exponential tilting in one coordinate translates the Gaussian mean.
When the coordinate is forgotten, this gives an exact integral identity
with an arbitrary integrable weight on the retained observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise

open MeasureTheory ProbabilityTheory Finset
open Divergence (observable)

variable {T : Type} [DecidableEq T] {S R : Finset T}

def shift (Y : T → ℝ) (i : T) (a : ℝ) := Function.update Y i (Y i + a)

theorem single_shift (y a x : ℝ) :
    gaussianPDFReal y 1 x * Real.exp (a*x) =
      Real.exp (a*y + a^2/2) * gaussianPDFReal (y+a) 1 x := by
  simp only [gaussianPDFReal, NNReal.coe_one, mul_one]
  rw [mul_assoc, mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add]
  congr 2
  ring

theorem phi_shift (R : Finset T) (Y : T → ℝ) (i : R) (a : ℝ) (x : R → ℝ) :
    phi R Y x * Real.exp (a*x i) =
      Real.exp (a*Y i + a^2/2) * phi R (shift Y i a) x := by
  unfold phi
  rw [← Fintype.prod_ite_eq' i (fun j => Real.exp (a*x j)),
    ← Fintype.prod_ite_eq' i (fun j => Real.exp (a*Y j + a^2/2)),
    ← prod_mul_distrib, ← prod_mul_distrib]
  refine prod_congr rfl fun j _ => ?_
  by_cases hj : j = i
  · subst j
    simp only [shift, Function.update_self]
    exact single_shift _ _ _
  · have hn : (j : T) ≠ (i : T) := fun h => hj (Subtype.ext h)
    simp only [ite_eq_right hj, shift, Function.update_of_ne hn, mul_one, one_mul]

theorem phi_shift_out (Y : T → ℝ) {i : T} (hi : i ∉ S) (a : ℝ) :
    phi S (shift Y i a) = phi S Y := by
  ext x
  refine prod_congr rfl fun j _ => ?_
  have hn : (j : T) ≠ i := fun h => hi (h ▸ j.property)
  rw [shift, Function.update_of_ne hn]

theorem tilted (h : S ⊆ R) (Y : T → ℝ) {i : R} (hi : (i : T) ∉ S)
    {f : (S → ℝ) → ℝ} (hf : Integrable (fun x => phi S Y x * f x)) (a : ℝ) :
    Integrable (fun x => phi R Y x * f (project h x) * Real.exp (a*x i)) ∧
      (∫ x, phi R Y x * f (project h x) * Real.exp (a*x i)) =
        Real.exp (a*Y i + a^2/2) * ∫ x, phi S Y x * f x := by
  have hs := phi_shift_out Y hi a
  have hi' : Integrable (fun x => phi S (shift Y i a) x * f x) := by rwa [hs]
  obtain ⟨hm, he⟩ := projected h (shift Y i a) hi'
  rw [hs] at he
  have hfun : (fun x => phi R Y x * f (project h x) * Real.exp (a*x i)) =
      fun x => Real.exp (a*Y i + a^2/2) * (phi R (shift Y i a) x * f (project h x)) := by
    ext x
    rw [mul_right_comm, phi_shift, mul_assoc]
  rw [hfun, integral_const_mul, he]
  exact ⟨hm.const_mul _, rfl⟩

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Noise
end
