module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched.Bias
public import Mathlib.MeasureTheory.Measure.Tilted
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! Control of a local mark under the joint law, continuity/quenched.md,
lines 51–56. Changing the potential costs one exponential factor in
the weight and a second one in the normalization. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched

open MeasureTheory

variable {Ω : Type*} [TopologicalSpace Ω] [MeasurableSpace Ω] [OpensMeasurableSpace Ω]
  [CompactSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] {F : Ω → ℝ} {D : ℝ}

theorem integral_tilted_le_exp_mul {V W : Ω → ℝ} (hV : Continuous V) (hW : Continuous W)
    (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x) (hD : ∀ x, |V x - W x| ≤ D) :
    (∫ x, F x ∂μ.tilted V) ≤ Real.exp (2 * D) * ∫ x, F x ∂μ.tilted W := by
  have hv : Integrable (fun x => Real.exp (V x)) μ :=
    hV.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hw : Integrable (fun x => Real.exp (W x)) μ :=
    hW.rexp.integrable_of_hasCompactSupport (.of_compactSpace _)
  have hz : (∫ x, Real.exp (W x) ∂μ) ≤ Real.exp D * ∫ x, Real.exp (V x) ∂μ := by
    rw [← integral_const_mul]
    refine integral_mono hw (hv.const_mul _) fun x => ?_
    rw [← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add]
    exact (le_abs_self _).trans ((abs_sub_comm _ _).trans_le (hD x))
  rw [integral_tilted,integral_tilted,← integral_const_mul]
  simp only [smul_eq_mul]
  refine integral_mono
    (((hV.rexp.div_const _).mul hF).integrable_of_hasCompactSupport (.of_compactSpace _))
    ((((hW.rexp.div_const _).mul hF).const_mul _).integrable_of_hasCompactSupport
      (.of_compactSpace _)) fun x => ?_
  rw [← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hF0 x)
  rw [← mul_div_assoc,div_le_div_iff₀ (integral_exp_pos hv) (integral_exp_pos hw)]
  have hx : Real.exp (V x) ≤ Real.exp D * Real.exp (W x) := by
    rw [← Real.exp_add,Real.exp_le_exp,← sub_le_iff_le_add]
    exact (abs_le.mp (hD x)).2
  refine (mul_le_mul hx hz (integral_exp_pos hw).le
    (mul_pos (Real.exp_pos _) (Real.exp_pos _)).le).trans_eq ?_
  rw [two_mul,Real.exp_add]
  ac_rfl

theorem sum_mass_mark_tilted_le {T : Type} [Fintype T] [DecidableEq T]
    {s : ℝ} {c : Fin 3 → ℝ} (hs : 0 ≤ s) (hc : ∀ i, 0 ≤ c i)
    (hle : s * (∑ i, c i) ≤ 1) (a : T) (j : Fin 3)
    {V : (T → Option (Fin 3)) → Ω → ℝ} (hV : ∀ ω, Continuous (V ω))
    (hF : Continuous F) (hF0 : ∀ x, 0 ≤ F x)
    (hD : ∀ ω x, |V (Function.update ω a (some j)) x - V ω x| ≤ D) :
    (∑ ω, mass s c ω * (if ω a = some j then ∫ x, F x ∂μ.tilted (V ω) else 0)) ≤
      Real.exp (2 * D) * s * c j * ∑ ω, mass s c ω * ∫ x, F x ∂μ.tilted (V ω) :=
  sum_mass_mark_le hs hc hle a j (fun ω => ∫ x, F x ∂μ.tilted (V ω))
    (fun ω => integral_tilted_le_exp_mul μ (hV _) (hV ω) hF hF0 (hD ω))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Quenched
