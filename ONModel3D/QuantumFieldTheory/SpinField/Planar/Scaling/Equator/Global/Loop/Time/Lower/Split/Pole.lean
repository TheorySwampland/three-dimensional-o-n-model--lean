module

public import UniqueCFT.Entropy.Contact.Gain
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Tactic.Linarith

/-! Finite mutual information excludes a nonzero simple pole in the test resolvent. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Splitting

open UniformSpace
open scoped TensorProduct

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {Ω : H} {A B : VonNeumannAlgebra H}

open UniqueCFT.Entropy.PulseWord.Algebra

variable {a b c d : H →L[ℂ] H}

open MeasureTheory Set UniqueCFT.Entropy.Kosaki

theorem no_pole (hi : FiniteInfo Ω A B) {c : ℝ}
    (h : ∀ t : ℝ, 0 < t → c/t ≤ resolvent Ω A B t) : c ≤ 0 := by
  by_contra! hc
  have hf : IntegrableOn (integrand (resolvent Ω A B)) (Ioo (0:ℝ) 1) :=
    IntegrableOn.mono_set hi Ioo_subset_Ioi_self
  have hu : IntegrableOn (fun _ => (1:ℝ)) (Ioo (0:ℝ) 1) :=
    integrableOn_const measure_Ioo_lt_top.ne
  have hv : IntegrableOn (fun x : ℝ => x ^ (-1:ℝ)) (Ioo (0:ℝ) 1) := by
    refine Integrable.mono_nonneg ((hf.add hu).div_const c) (by fun_prop) ?_ ?_
    · filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      exact Real.rpow_nonneg ht.1.le _
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    change t ^ (-1:ℝ) ≤ (integrand (resolvent Ω A B) t + 1)/c
    rw [Real.rpow_neg_one,le_div_iff₀ hc,inv_mul_eq_div,integrand]
    have h₀ : 1 / (1+t) ≤ 1 :=
      (div_le_one (add_pos one_pos ht.1)).mpr (le_add_of_nonneg_right ht.1.le)
    linarith only [h t ht.1,h₀]
  exact (lt_irrefl (-1:ℝ)) ((intervalIntegral.integrableOn_Ioo_rpow_iff one_pos).mp hv)

end Splitting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
