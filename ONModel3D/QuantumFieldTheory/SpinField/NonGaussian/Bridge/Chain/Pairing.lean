module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Extraction
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Removal
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Family

/-! The normalized magnetic moment is an iterated bridge integral. The last stay and the residual response are read in the same squared radii as the original chain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

variable {w : I → ℝ}

theorem integrable_end (hq : 0 ≤ q) (a b : I) {F : (I → ℝ) → ℝ} (hf : Continuous F) :
    Integrable (fun t => F (t 0)) (Marked.law g q a b) := by
  let := Marked.law_finite g a b hq
  obtain ⟨C,hC⟩ := (isCompact_Icc (a := 0) (b := q)).bddAbove_image hf.norm.continuousOn
  refine (integrable_const C).mono'
    (hf.measurable.comp (measurable_pi_apply 0)).aestronglyMeasurable ?_
  filter_upwards [Marked.law_bound g a b hq] with t ht
  exact hC ⟨t 0,ht,rfl⟩

theorem integrate_labels (hq : 0 ≤ q) (w : I → ℝ) (k : ℕ) (a b : I) :
    labelSum w k (fun p => labelSum w k (fun n =>
        ∫ t, residual g (t 0) p n ∂Marked.law g q a b)) =
      ∫ t, raw g w k (t 0) ∂Marked.law g q a b := by
  have he (p : I → ℕ) := labelSum_integral w k
    (f := fun n (t : History I) => residual g (t 0) p n)
    (fun n => integrable_end g hq a b (continuous_residual g p n))
  simp_rw [fun p => (he p).2]
  exact (labelSum_integral w k (fun p => (he p).1)).2

theorem carry_raw (hq : 0 ≤ q) (w : I → ℝ) (k : ℕ) (a : I) :
    carry g w k a q = ∑ b, ((k:ℝ)+1)*w b *
      ∫ t, raw g w k (t 0) ∂Marked.law g q a b := by
  have he (p : I → ℕ) :
      labelSum w (k+1) (residual g q (p+Pi.single a 1)) =
      ∑ b, ((k:ℝ)+1)*w b * labelSum w k
        (fun n => ∫ t, residual g (t 0) p n ∂Marked.law g q a b) := by
    let F (b : I) (n : I → ℕ) := ∫ t, residual g (t 0) p n ∂Marked.law g q a b
    have hh : residual g q (p+Pi.single a 1) =
        fun n => ∑ b, release b (F b) n := funext (extract g hq a p)
    rw [hh,labelSum_sum w (k+1) _ (fun b => release b (F b))]
    exact Finset.sum_congr rfl fun b _ => release_labels w k b (F b)
  simp only [carry,he]
  rw [labelSum_sum]
  exact Finset.sum_congr rfl fun b _ => by rw [labelSum_mul,integrate_labels g hq]

theorem carry_eq (hq : 0 ≤ q) (w : I → ℝ) (k : ℕ) (a : I) :
    carry g w k a q / (↑(k+1).factorial:ℝ) =
      ∑ b, w b * ∫ t, family g w k (t 0) ∂Marked.law g q a b := by
  rw [carry_raw g hq,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,Finset.sum_div]
  refine Finset.sum_congr rfl fun b _ => ?_
  simp only [family,integral_div]
  have hp : 0 < (↑k.factorial:ℝ) := by positivity
  field_simp

theorem family_succ (hq : 0 ≤ q) (w : I → ℝ) (k : ℕ) :
    family g w (k+1) q = ∑ a, w a *
      ∑ b, w b * ∫ t, family g w k (t 0) ∂Marked.law g q a b := by
  rw [family,raw_succ,Finset.sum_div]
  exact Finset.sum_congr rfl fun a _ => by rw [mul_div_assoc,carry_eq g hq]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
