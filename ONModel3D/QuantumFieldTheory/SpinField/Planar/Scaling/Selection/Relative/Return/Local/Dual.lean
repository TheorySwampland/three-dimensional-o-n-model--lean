module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Increment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Reference.LocalTest.Cutoff
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Testing only with finite letter tables recovers the Lᵖ norm of
a regular test. The optimizing test is taken separately in each
finite table before passing to the original probability space. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local

open Reference MeasureTheory Filter Finset Meet Meet.Reading Meet.Reading.Orbit
open LocalTest (regular)
open scoped ENNReal RealInnerProductSpace Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q : Letters A} {b : ℕ} {K : Channel b A} {hk : K.push q = q}

omit [Nonempty A] in
theorem table_lpNorm_real (q : Letters A) (T : Finset Site) (f : (↥T → A) → ℝ) {p : ℝ}
    (hp : 0 < p) :
    lpNorm ((Hilbert.tests q).expand T f) (ENNReal.ofReal p) q.toMeasure =
      (∑ i, entries q T i * ‖f i‖^p) ^ p⁻¹ := by
  let y := (Hilbert.tests q).expand T f
  let F (i : ↥T → A) := ‖f i‖^p
  have hF : Measurable F := measurable_of_finite _
  have ht := T.measurable_restrict (X := fun _ : Site => A)
  rw [lpNorm_eq_integral_norm_rpow_toReal (ENNReal.ofReal_pos.mpr hp).ne' (by simp)
    (Lp.memLp y).aestronglyMeasurable,ENNReal.toReal_ofReal hp.le]
  congr 1
  rw [integral_congr_ae (show (fun σ => ‖y σ‖^p) =ᵐ[q.toMeasure] F ∘ T.restrict from
    (Terminal.evaluate_word q T f).fun_comp (fun z : ℝ => ‖z‖^p))]
  simp only [Function.comp_apply]
  rw [← integral_map ht.aemeasurable hF.aestronglyMeasurable,integral_fintype Integrable.of_finite]
  apply sum_congr rfl
  intro i _
  rw [smul_eq_mul,measureReal_def,Measure.map_apply ht (measurableSet_singleton _)]
  rfl

private theorem dual_mul {p : ℝ} (hp : 2 ≤ p) (u : ℝ) :
    u * (u * ‖u‖^(p-2)) = ‖u‖^p := by
  by_cases hu : u = 0
  · subst u
    simp [Real.zero_rpow (show p ≠ 0 by linarith)]
  rw [← mul_assoc,← pow_two,← sq_abs,← Real.norm_eq_abs,← Real.rpow_two,
    ← Real.rpow_add (norm_pos_iff.mpr hu)]
  congr 1
  ring

private theorem dual_pow {p r : ℝ} (hpr : p.HolderConjugate r) (u : ℝ) :
    ‖u * ‖u‖^(p-2)‖^r = ‖u‖^p := by
  by_cases hu : u = 0
  · subst u
    simp [Real.zero_rpow hpr.symm.ne_zero,Real.zero_rpow hpr.ne_zero]
  rw [norm_mul,Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _)]
  have h₁ : ‖u‖ * ‖u‖^(p-2) = ‖u‖^(p-1) := by
    nth_rw 1 [← Real.rpow_one ‖u‖]
    rw [← Real.rpow_add (norm_pos_iff.mpr hu)]
    congr 1
    ring
  rw [h₁,← Real.rpow_mul (norm_nonneg u),hpr.sub_one_mul_conj]

private theorem localized_norm_of_pair {p : ℕ} (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (x : Hilbert q) (T : Finset Site)
    (h : ∀ (g : (↥T → A) → ℝ) (r : ℝ), (p:ℝ).HolderConjugate r →
      |⟪x,(Hilbert.tests q).expand T g⟫| ≤
        C * lpNorm ((Hilbert.tests q).expand T g) (ENNReal.ofReal r) q.toMeasure) :
    lpNorm ((source hk).localize T x) p q.toMeasure ≤ C := by
  have hp' : (2:ℝ) ≤ p := by exact_mod_cast hp
  let r := Real.conjExponent (p:ℝ)
  have hpr : (p:ℝ).HolderConjugate r := Real.HolderConjugate.conjExponent (by linarith)
  let a : (↥T → A) → ℝ := fun i => (source hk).average T i x
  let g (i : ↥T → A) := a i * ‖a i‖^((p:ℝ)-2)
  let I := ∑ i, entries q T i * ‖a i‖^(p:ℝ)
  have hI : 0 ≤ I := sum_nonneg fun i _ =>
    mul_nonneg ((source hk).positive T i).le (Real.rpow_nonneg (norm_nonneg _) _)
  have hpair : ⟪x,(Hilbert.tests q).expand T g⟫ = I := by
    rw [real_inner_comm,Tests.expand,sum_inner]
    apply sum_congr rfl
    intro i _
    rw [real_inner_smul_left]
    have hi := (source hk).weighted_average T i x
    change entries q T i * a i = ⟪(Hilbert.tests q).word T i,x⟫ at hi
    rw [← hi,mul_comm (g i),mul_assoc,show g i = a i * ‖a i‖^((p:ℝ)-2) from rfl,dual_mul hp']
  have htest : lpNorm ((Hilbert.tests q).expand T g) (ENNReal.ofReal r) q.toMeasure = I^r⁻¹ := by
    rw [table_lpNorm_real q T g hpr.symm.pos]
    simp only [I,g,dual_pow hpr]
  have hbound := h g r hpr
  rw [hpair,abs_of_nonneg hI,htest] at hbound
  rw [Sample.localize_apply,Sample.projection,← ENNReal.ofReal_natCast,
    table_lpNorm_real q T a hpr.pos]
  change I^((p:ℝ)⁻¹) ≤ C
  rcases hI.eq_or_lt with hz|hz
  · rw [← hz,Real.zero_rpow hpr.inv_pos.ne']
    exact hC
  · apply (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hz r⁻¹)).mp
    rw [← Real.rpow_add hz,hpr.symm.inv_add_inv_eq_one,Real.rpow_one,mul_comm]
    exact hbound

/-- A pairing estimate against every finite letter table controls
the full Lᵖ norm on the same regular letter space. -/
theorem norm_of_pair {p : ℕ} (hp : 2 ≤ p) {C : ℝ} (hC : 0 ≤ C)
    (x : regular hk)
    (h : ∀ (T : Finset Site) (g : (↥T → A) → ℝ) (r : ℝ), (p:ℝ).HolderConjugate r →
      |⟪x.val,(Hilbert.tests q).expand T g⟫| ≤
        C * lpNorm ((Hilbert.tests q).expand T g) (ENNReal.ofReal r) q.toMeasure) :
    lpNorm x.val p q.toMeasure ≤ C := by
  have hstage (n : ℕ) : eLpNorm ((source hk).localize (cubes.box n) x.val) p q.toMeasure ≤
      ENNReal.ofReal C := by
    rw [← ofReal_lpNorm (LocalTest.local_moment hk (cubes.box n) x.val p)]
    exact ENNReal.ofReal_le_ofReal (localized_norm_of_pair (hk := hk) hp hC x.val _ (h _))
  have ht : Tendsto (fun n => (source hk).localize (cubes.box n) x.val) atTop (𝓝 x.val) :=
    x.property.1.1
  have hl := eLpNorm_le_of_tendstoInMeasure (.of_forall hstage)
    (tendstoInMeasure_of_tendsto_Lp ht) (fun _ => (Lp.memLp _).aestronglyMeasurable)
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hl
  simpa only [toReal_eLpNorm,ENNReal.toReal_ofReal hC] using he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Local
end
