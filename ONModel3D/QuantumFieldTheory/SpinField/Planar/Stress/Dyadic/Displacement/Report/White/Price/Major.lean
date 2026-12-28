module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Likelihood

/-!
# An integrable exponential envelope on finite white tables
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price

open Filter MeasureTheory ProbabilityTheory
open Gaussian (Table law likelihood)
open scoped Topology

variable {I : Type} [Fintype I] {K : Set ℝ} {F G : ℝ → Table I → ℝ} {a b t : ℝ}

def major (a : ℝ) (z : Table I) := Real.exp (a * (1 + ‖z‖))

theorem major_mono (h : a ≤ b) (z : Table I) : major a z ≤ major b z :=
  Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right h (by positivity))

theorem major_mul (a b : ℝ) (z : Table I) :
    major a z * major b z = major (a+b) z := by
  simp only [major,add_mul,Real.exp_add]

theorem major_lower (ha : 0 ≤ a) (z : Table I) : a ≤ major a z := by
  apply le_trans _ (Real.add_one_le_exp _)
  nlinarith only [mul_nonneg ha (norm_nonneg z)]

private theorem exp_coordinate (a : ℝ) (i : I) :
    Integrable (fun z => Real.exp (a * z i)) (law I) :=
  (measurePreserving_eval (fun _ : I => gaussianReal 0 1) i).integrable_comp_of_integrable
    (integrable_exp_mul_gaussianReal a)

private theorem envelope (ha : 0 ≤ a) (z : Table I) :
    Real.exp (a*‖z‖) ≤ 1 + ∑ i, (Real.exp (a*z i) + Real.exp (-a*z i)) := by
  by_cases h : (Finset.univ : Finset I).Nonempty
  · obtain ⟨i,hi,hm⟩ := Finset.exists_max_image _ (fun j => ‖z j‖) h
    have hn : ‖z‖ ≤ ‖z i‖ :=
      (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr (fun j => hm j (Finset.mem_univ _))
    rw [Real.norm_eq_abs] at hn
    have he : Real.exp (a*|z i|) ≤ Real.exp (a*z i)+Real.exp (-a*z i) := by
      rcases le_total 0 (z i) with ht|ht
      · rw [abs_of_nonneg ht]
        exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [abs_of_nonpos ht, mul_neg,neg_mul]
        exact le_add_of_nonneg_left (Real.exp_pos _).le
    refine (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hn ha)).trans (he.trans ?_)
    exact (Finset.single_le_sum (f := fun j => Real.exp (a*z j)+Real.exp (-a*z j))
      (fun _ _ => by positivity) hi).trans (le_add_of_nonneg_left zero_le_one)
  · have hz : z = 0 := funext fun i => False.elim (h ⟨i,Finset.mem_univ _⟩)
    rw [hz,norm_zero,mul_zero,Real.exp_zero]
    exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)

theorem major_integrable (I : Type) [Fintype I] (ha : 0 ≤ a) :
    Integrable (major a) (law I) := by
  have hh := integrable_finsetSum (Finset.univ : Finset I) fun i _ =>
    (exp_coordinate a i).fun_add (exp_coordinate (-a) i)
  have hc : Continuous (major (I := I) a) := by unfold major; fun_prop
  refine (((integrable_const 1).fun_add hh).const_mul (Real.exp a)).mono'
    hc.aestronglyMeasurable (.of_forall fun z => ?_)
  rw [Real.norm_eq_abs,major,abs_of_pos (Real.exp_pos _),mul_add,mul_one,Real.exp_add]
  exact mul_le_mul_of_nonneg_left (envelope ha z) (Real.exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.White.Price
end
