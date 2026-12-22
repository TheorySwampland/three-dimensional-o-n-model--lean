module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Ensemble
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Power

/-! Transfer the labelled time moments and residual weights between the real endpoint integral and the nonnegative word sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

variable {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ}

variable {W : J → I → ℝ} {f : (I → ℝ) → ℝ}

def dose (w : I → ℝ) (q r : I → ℝ) := ∑ i, w i * (q i-r i)
def total (W : J → I → ℝ) (S : Finset J) (q r : I → ℝ) :=
  ∏ j ∈ S, dose (W j) q r
def coeff (W : J → I → ℝ) (j : J) (i : I) := ENNReal.ofReal (W j i)

omit [DecidableEq I] in
theorem dose_cont (w q : I → ℝ) : Continuous (dose w q) := by unfold dose;fun_prop

omit [DecidableEq I] [DecidableEq J] in
theorem total_cont (W : J → I → ℝ) (S : Finset J) (q : I → ℝ) :
    Continuous (total W S q) := continuous_finsetProd _ fun _ _ => dose_cont ..

omit [DecidableEq I] in
theorem dose_nonneg (hw : 0 ≤ w) (h : r ≤ q) : 0 ≤ dose w q r :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hw _) (sub_nonneg.mpr (h i))

omit [DecidableEq I] [DecidableEq J] in
theorem total_nonneg (hW : 0 ≤ W) (S : Finset J) (h : r ≤ q) : 0 ≤ total W S q r :=
  Finset.prod_nonneg fun j _ => dose_nonneg (hW j) h

omit [DecidableEq I] in
theorem ofReal_dose (hw : 0 ≤ w) (h : r ≤ q) :
    ENNReal.ofReal (dose w q r) = lag (fun i => ENNReal.ofReal (w i)) q r := by
  rw [dose,lag,ENNReal.ofReal_sum_of_nonneg
    (fun i _ => mul_nonneg (hw i) (sub_nonneg.mpr (h i)))]
  exact Finset.sum_congr rfl fun i _ => ENNReal.ofReal_mul (hw i)

omit [DecidableEq I] [DecidableEq J] in
theorem ofReal_total (hW : 0 ≤ W) (S : Finset J) (h : r ≤ q) :
    ENNReal.ofReal (total W S q r) = price (coeff W) S q r := by
  rw [total,price,ENNReal.ofReal_prod_of_nonneg (fun j _ => dose_nonneg (hW j) h)]
  exact Finset.prod_congr rfl fun j _ => ofReal_dose (hW j) h

theorem integral_nonneg (g : Graph I E) (w : I → ℝ) (k : ℕ)
    (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) : 0 ≤ ∫ r, f r ∂ensemble g w k :=
  integral_nonneg_of_ae ((ensemble_bound g w k).mono fun _ hr => hn _ hr.1 hr.2)

theorem integral_eq (g : Graph I E) (hw : 0 ≤ w) (k : ℕ)
    (hc : Continuous f) (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) :
    ENNReal.ofReal (∫ r, f r ∂ensemble g w k) =
      iterate (mix g w w) k (fun r => Z g r * ENNReal.ofReal (f r)) 1 / Z g 1 := by
  rw [ofReal_integral_eq_lintegral_ofReal (ensemble_integrable g hw k hc)
    ((ensemble_bound g w k).mono fun _ hr => hn _ hr.1 hr.2)]
  exact lintegral_ensemble g w k (F := fun r => ENNReal.ofReal (f r)) hc.measurable.ennreal_ofReal

theorem cost_eq (g : Graph I E) (hw : 0 ≤ w) (k : ℕ) (hW : 0 ≤ W) (S : Finset J)
    (hc : Continuous f) (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) :
    ENNReal.ofReal (∫ r, total W S 1 r * f r ∂ensemble g w k) =
      counted (mix g w w) (coeff W) k S (fun r => Z g r * ENNReal.ofReal (f r)) 1 / Z g 1 := by
  rw [integral_eq g hw k (f := fun r => total W S 1 r * f r) ((total_cont W S 1).mul hc)
      (fun r hr hu => mul_nonneg (total_nonneg hW S hu) (hn r hr hu)),
    counted_eq _ _ _ _ (show Measurable (fun r => Z g r * ENNReal.ofReal (f r)) from
      (measurable_Z g).mul hc.measurable.ennreal_ofReal) zero_le_one]
  congr 1
  refine iterate_congr _ _ zero_le_one fun r _ hr => ?_
  rw [ENNReal.ofReal_mul (total_nonneg hW S hr),ofReal_total hW S hr,mul_left_comm]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
