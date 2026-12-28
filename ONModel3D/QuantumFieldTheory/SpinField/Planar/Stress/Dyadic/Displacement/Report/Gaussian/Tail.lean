module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Report.Gaussian.Mismatch
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import ONModel3D.StatisticalMechanics.Stiffness.Stem.Tested

/-!
# A density moment gives a dimension-independent truncation estimate
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian

open MeasureTheory ProbabilityTheory Gap.Report

variable {I : Type} [Fintype I] {a b c t u : ℝ}

variable {H C M p : ℝ} {f : Table I → ℝ}

/-- A scalar split into a bounded-density part and its remainder.
The cutoff grows geometrically in the depth of the real expansion. -/
theorem truncate {q x : ℝ} (hx : 0 ≤ x) (hq : |q| ≤ M) (hp : 0 < p) (hH : 0 < H)
    (hs : 16 ≤ H ^ p) (N : ℕ) :
    x * |q| ≤ (1/16:ℝ)^N * M * x^(p+1) + H^N * |q| := by
  have hM := (abs_nonneg _).trans hq
  rcases le_total x (H^N) with h|h
  · exact (mul_le_mul_of_nonneg_right h (abs_nonneg q)).trans
      (le_add_of_nonneg_left (by positivity))
  have hi : (16:ℝ)^N ≤ x ^ p := by
    refine (pow_le_pow_left₀ (by norm_num) hs N).trans ?_
    rw [← Real.rpow_mul_natCast hH.le, mul_comm p, Real.rpow_natCast_mul hH.le]
    exact Real.rpow_le_rpow (by positivity) h hp.le
  have hw : 1 ≤ (1/16:ℝ)^N * x ^ p := by
    rw [one_div, inv_pow, le_inv_mul_iff₀ (by positivity),mul_one]
    exact hi
  refine le_add_of_le_of_nonneg ?_ (by positivity)
  rw [Real.rpow_add_one' hx (by positivity)]
  exact (mul_le_mul_of_nonneg_left hq hx).trans
    ((le_mul_of_one_le_left (mul_nonneg hx hM) hw).trans_eq (by ring))

theorem absolute (hf : Test f M) (hb : 0 ≤ b) (he : Flow.energy (law I) f ≤ b^2) :
    (∫ z, |f z| ∂law I) ≤ b := by
  have hi : MemLp (fun z => |f z|) 2 (law I) :=
    MemLp.of_bound hf.1.abs.aestronglyMeasurable M (.of_forall fun z =>
      by simpa only [Real.norm_eq_abs,abs_abs] using hf.2 z)
  have hh := StatisticalMechanics.Stiffness.Stem.sq_integral_le hi
  simp only [sq_abs] at hh
  exact le_of_sq_le_sq (hh.trans he) hb

theorem truncation {w : Table I → ℝ} (hw : ∀ z, 0 ≤ w z) (hi : Integrable w (law I))
    (hp : 0 < p) (hH : 0 < H) (hs : 16 ≤ H ^ p)
    (hh : Integrable (fun z => w z ^ (p+1)) (law I))
    (hC : 1 ≤ C) (hm : (∫ z, w z ^ (p+1) ∂law I) ≤ C)
    (N : ℕ) (hM : 0 ≤ M) (hb : 0 ≤ b) (hf : Test f M)
    (he : Flow.energy (law I) f ≤ b^2) :
    (∫ z, w z * |f z| ∂law I) ≤ C * ((1/16:ℝ)^N * M + H^N * b) := by
  have hk := hi.mul_bdd hf.1.abs.aestronglyMeasurable (c := M)
    (.of_forall fun z => by simpa only [Real.norm_eq_abs,abs_abs] using hf.2 z)
  have hf' := (hf.integrable (law I)).abs
  refine (integral_mono hk ((hh.const_mul ((1/16:ℝ)^N * M)).fun_add
    (hf'.const_mul (H^N))) (fun z => truncate (hw z) (hf.2 z) hp hH hs N)).trans ?_
  rw [integral_add (hh.const_mul _) (hf'.const_mul _),integral_const_mul,
    integral_const_mul, mul_add]
  exact add_le_add ((mul_le_mul_of_nonneg_left hm (by positivity)).trans_eq (mul_comm _ _))
    ((mul_le_mul_of_nonneg_left (absolute hf hb he) (by positivity)).trans
      (le_mul_of_one_le_left (by positivity) hC))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Report.Gaussian
end
