module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Test

/-! Move the last labelled chain to the front. The price of dropping vacuum probes is bounded by the product of total times on all chains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [DecidableEq I] [Fintype I] [DecidableEq J]
  {b c : Kernel I} {F H : Reading I} {q r u : I → ℝ} {v : J → I → ℝ≥0∞}
  {S T : Finset J} {k n j : ℕ}

variable {E : Type} [Fintype E] {g : Graph I E} {w : I → ℝ}
variable {W : J → I → ℝ} {V : I → ℝ}

theorem last_le (b : Kernel I) (v : J → I → ℝ≥0∞) (k : ℕ) (U : Finset J)
    (F : Reading I) (q : I → ℝ) :
    act (assigned v U b) (iterate b k F) q ≤ counted b v (k+1) U F q := by
  rw [counted]
  have he := Finset.single_le_sum (f := fun T =>
    act (assigned v T b) (counted b v k (U \ T) F) q) (fun _ _ => zero_le)
    (Finset.mem_powerset.mpr (Finset.Subset.refl U))
  rwa [Finset.sdiff_self,counted_empty] at he

theorem marked_cost (g : Graph I E) (hw : 0 ≤ w) (hW : 0 ≤ W) (U : Finset J)
    {f : (I → ℝ) → ℝ} (hc : Continuous f) (hn : ∀ r, 0 ≤ r → r ≤ 1 → 0 ≤ f r) :
    act (assigned (coeff W) U (mix g w w)) (fun r => Z g r * ENNReal.ofReal (f r)) 1 /
        Z g 1 = ENNReal.ofReal (∫ r, total W U 1 r * f r ∂ensemble g w 1) := by
  have hm : Measurable (fun r => Z g r * ENNReal.ofReal (f r)) :=
    (measurable_Z g).mul hc.measurable.ennreal_ofReal
  rw [cost_eq g hw _ hW _ hc hn,counted_eq _ _ _ _ hm zero_le_one,
    assigned_eq _ _ _ hm]
  rfl

omit [DecidableEq J] in
theorem gap_le (g : Graph I E) (hw : 0 ≤ w) (hv : variance g w 1 = 1)
    (hW : 0 ≤ W) (hV : ∀ i, W i ≤ V) (U : Finset J) (k : ℕ) :
    |moment g w 1 W U - ∫ r, total W U 1 r * family g w k r ∂ensemble g w 1| ≤
      Real.sqrt (powerTime g w V 1 (U.card*2)) *
        Real.sqrt (1-family g w (1+k) 1) := by
  have hi := ensemble_finite g hw 1
  have hm : Integrable (fun r => total W U 1 r * family g w k r) (ensemble g w 1) :=
    ensemble_integrable _ hw _ ((total_cont ..).mul (continuous_family ..))
  have hh := test g hw 1 hW hV U (B := 1) (f := fun r => 1-family g w k r)
    (continuous_const.sub (continuous_family ..)) (fun r hr hu =>
      ⟨sub_nonneg.mpr (unit_family g hw hv k hr hu),sub_le_self _ (family_nonneg g hw k r)⟩)
  rw [one_mul,integral_sub (integrable_const _) (ensemble_integrable g hw 1
    (continuous_family g w k)),integral_const,family_real _ hw,smul_eq_mul,mul_one,
      family_one,hv,marginal g hw] at hh
  simp only [mul_sub,mul_one] at hh
  rw [integral_sub (ensemble_integrable g hw _ (total_cont W U 1)) hm] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks
end
