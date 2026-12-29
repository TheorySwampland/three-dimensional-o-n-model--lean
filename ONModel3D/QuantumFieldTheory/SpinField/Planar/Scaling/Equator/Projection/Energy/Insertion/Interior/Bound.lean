module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Interior.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Leibniz.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Energy.Insertion.Factorial.Definition
import Mathlib.Tactic.Positivity

/-! The ordered time derivative is taken in one direction, with
weight i+1 on leg i. Its vacuum reading costs one joint Gevrey
factor and the same pointwise depth bound at every order. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Interior

open Critical QFTInfra.Foundation QFTInfra.WightmanAxiom
open MeasureTheory Filter Complex Set
open scoped ContDiff

variable {n : ℕ} {B A Δ t : ℝ} {F : ComplexConfig 2 n → ℂ}

theorem real_test (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i)) :
    ContDiff ℝ ∞ (fun x : Config 2 n => ∏ i, f i (x i)) ∧
    HasCompactSupport (fun x : Config 2 n => ∏ i, f i (x i)) := by
  have hk : IsCompact {x : Config 2 n | ∀ i, x i ∈ tsupport ⇑(f i)} :=
    isCompact_pi_infinite (fun i => (hf i).isCompact)
  refine ⟨contDiff_prod (fun i _ => ((f i).smooth ⊤).comp (contDiff_apply ℝ _ i)),
    hk.of_isClosed_subset (isClosed_tsupport _) (closure_minimal ?_ hk.isClosed)⟩
  exact fun _ h i => subset_tsupport _ (Function.mem_support.mpr
    (Finset.prod_ne_zero_iff.mp h i (Finset.mem_univ i)))

theorem reading_bound (hA : 1 ≤ A) (hB : 1 ≤ B) (ht : 0 < t)
    (f : Fin n → RealTest) (hf : ∀ i, HasCompactSupport ⇑(f i))
    (hb : ∀ i j, (∫ x, ‖Gevrey.timeJet j (f i) x‖) ≤ B^(j+1) * (j.factorial : ℝ)^(5/4:ℝ))
    (hF : ∀ x, ‖F (approach x (steps n) t)‖ ≤ A^n * t^(-(Δ*n)))
    (j : ℕ) :
    ‖reading F (steps n) (fun x => ∏ i, f i (x i)) j t‖ ≤ budget A B n j * t^(-(Δ*n)) := by
  have hA' := zero_lt_one.trans_le hA
  let L := A^n * t^(-(Δ*n))
  have hL : 0 ≤ L := by unfold L; positivity
  obtain ⟨hg,hc⟩ := real_test f hf
  have hi : Integrable (fun x => ‖jet (steps n) j (fun z => ∏ i, f i (z i)) x‖) :=
    ((jet_smooth (steps n) hg j).continuous.integrable_of_hasCompactSupport
    (jet_compact (steps n) hc j)).norm
  rw [reading,norm_mul,norm_pow,norm_neg,norm_I,one_pow,one_mul]
  refine (norm_integral_le_of_norm_le (hi.const_mul L) ?_).trans ?_
  · refine .of_forall fun x => ?_
    rw [norm_mul,norm_real]
    exact mul_le_mul_of_nonneg_right (hF x) (norm_nonneg _)
  rw [integral_const_mul]
  refine (mul_le_mul_of_nonneg_left (jet_l1_bound hB (by norm_num : (1:ℝ) ≤ 5/4)
    f hf hb j) hL).trans_eq ?_
  unfold L budget
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Entire.Energy.Insertion.Interior
