module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Scale

/-! The fourth moment of the actual exterior dipole uses four eighth
moments of magnetic coordinates. A common bound on the zoom orbit
survives every sufficiently fine mesh at each fixed radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode

open Critical Collision Filter MeasureTheory
open scoped Topology ComplexConjugate

variable {R : Row} {G : ℝ → ℝ} {x : ℝ} {P : FieldLaw 2} {η : ℝ} {L : ℕ → Row}

private theorem read_zoom (hx : 0 < x) (hg : 0 < G x) (A : Dipole) (ω : Field 2) :
    A.read ((Real.sqrt (G x))⁻¹ • ω.comp (spatial x)) =
      (G x)⁻¹ * (A.scale x).read ω := by
  have hm (f : RealTest) :
      magnetic ((Real.sqrt (G x))⁻¹ • ω.comp (spatial x)) f =
        ((Real.sqrt (G x))⁻¹ : ℝ) * magnetic ω (resize f x) := by
    simp only [magnetic, smul_apply, ContinuousLinearMap.comp_apply,
      spatial_component hx, smul_eq_mul, Complex.ofReal_mul]
    ring
  rw [Dipole.read, hm, hm]
  have he (a : ℝ) (z w : ℂ) :
      ((a : ℂ) * z * conj ((a : ℂ) * w)).re = a^2 * (z * conj w).re := by
    rw [map_mul, Complex.conj_ofReal, mul_mul_mul_comm, ← Complex.ofReal_mul,
      Complex.re_ofReal_mul, sq]
  rw [he, inv_pow, Real.sq_sqrt hg.le]
  rfl

theorem fourth (R : Row) (hx : 0 < x) (hg : 0 < G x) (A : Dipole) :
    (∫ σ, (R.test G A x σ)^4 ∂R.state.toMeasure) =
      ∫ ω, (A.read ω)^4 ∂(zoom R.field G x).toMeasure := by
  have hc : Continuous (fun ω : Field 2 => (Real.sqrt (G x))⁻¹ • ω.comp (spatial x)) :=
    (continuous_const_smul _).comp ((spatial x).precomp ℝ).continuous
  erw [zoom_map, ProbabilityMeasure.toMeasure_map, integral_map hc.measurable.aemeasurable
    (A.continuous_read.pow 4).aestronglyMeasurable]
  erw [Row.field, law, ProbabilityMeasure.toMeasure_map, integral_map
    ((lattice_scaled R.raw R.z) _).1.aemeasurable
    ((A.continuous_read.comp hc).pow 4).aestronglyMeasurable]
  exact integral_congr_ae (.of_forall fun σ =>
    congrArg (· ^ 4) (read_zoom hx hg A _).symm)

private theorem fourth_le (a b c d : ℝ) :
    (a*b+c*d)^4 ≤ 8*(a^8+b^8+c^8+d^8) := by
  have h (x y : ℝ) : (x+y)^2 ≤ 2*(x^2+y^2) := by nlinarith [sq_nonneg (x-y)]
  have hu (x y : ℝ) : (x*y)^4 ≤ x^8+y^8 := by
    nlinarith only [sq_nonneg (x^4-y^4),sq_nonneg (x^4),sq_nonneg (y^4)]
  have hv := pow_le_pow_left₀ (sq_nonneg _) (h (a*b) (c*d)) 2
  nlinarith only [hv,h ((a*b)^2) ((c*d)^2),hu a b,hu c d]

private theorem coordinate (A : Dipole) (ω : Field 2) :
    (A.read ω)^4 ≤ 8*((ω (componentTest 0 A.1))^8 + (ω (componentTest 0 A.2))^8 +
      (ω (componentTest 1 A.1))^8 + (ω (componentTest 1 A.2))^8) := by
  simpa [Dipole.read,magnetic,Complex.mul_re] using
    fourth_le (ω (componentTest 0 A.1)) (ω (componentTest 0 A.2))
      (ω (componentTest 1 A.1)) (ω (componentTest 1 A.2))

private theorem sum_bound {A : Dipole} {B D : ℝ} {f g u v : Field 2 → ℝ}
    (h : ∀ ω, (A : Dipole).read ω ^ 4 ≤ 8 * (f ω + g ω + u ω + v ω))
    (hf : Integrable f P.toMeasure ∧ (∫ ω, f ω ∂P.toMeasure) ≤ B)
    (hg : Integrable g P.toMeasure ∧ (∫ ω, g ω ∂P.toMeasure) ≤ D)
    (hu : Integrable u P.toMeasure ∧ (∫ ω, u ω ∂P.toMeasure) ≤ B)
    (hv : Integrable v P.toMeasure ∧ (∫ ω, v ω ∂P.toMeasure) ≤ D) :
    (∫ ω, (A : Dipole).read ω ^ 4 ∂P.toMeasure) ≤ 8 * (B+D+B+D) := by
  have hi := ((hf.1.add hg.1).add hu.1).add hv.1
  refine (integral_mono_of_nonneg (.of_forall fun _ => by positivity)
    (hi.const_mul 8) (.of_forall h)).trans ?_
  rw [integral_const_mul, integral_add' ((hf.1.add hg.1).add hu.1) hv.1,
    integral_add' (hf.1.add hg.1) hu.1, integral_add' hf.1 hg.1]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add (add_le_add hf.2 hg.2) hu.2) hv.2)
    (by norm_num)

theorem fourth_upper (hl : HasFieldLimit atTop (fun i => (L i).field) P)
    (ho : Reheat.Orbit P G η) (A : Dipole) :
    ∃ J > (0:ℝ), ∀ x > (0:ℝ), ∀ᶠ i in atTop,
      (∫ σ, ((L i).test G A x σ)^4 ∂(L i).state.toMeasure) ≤ J := by
  obtain ⟨_, D, hd⟩ := ho.bound
  let B (f : RealTest) :=
    D ^ 4 * (2 * (4 * Real.exp 1 * 4) ^ 4 * (envelopeConstant * testSize f) ^ 8) + 1
  refine ⟨8*(B A.1+B A.2+B A.1+B A.2), by unfold B; positivity, fun x hx => ?_⟩
  have hu : HasFieldLimit atTop (fun i => zoom (L i).field G x) (zoom P G x) :=
    fieldLimit_map_smul (Reheat.precomp_limit hl (spatial x)) tendsto_const_nhds
  have he (j : Fin (2 : ℕ+)) (f : RealTest) : ∀ᶠ i in atTop,
      Integrable (fun ω : Field 2 => (ω (componentTest j f)) ^ 8)
        (zoom (L i).field G x).toMeasure ∧
      (∫ ω : Field 2, (ω (componentTest j f)) ^ 8 ∂(zoom (L i).field G x).toMeasure) ≤ B f := by
    obtain ⟨_, hi, ht⟩ := hu.2 8 (fun _ => componentTest j f)
    simp only [mixedMoment, Fin.prod_const] at hi ht
    have hb := ((hd x hx).2.even j 4 f).2
    norm_num only [Nat.cast_ofNat, Nat.reduceMul] at hb
    exact (ht.eventually_le_const (hb.trans_lt (lt_add_one _))).mono fun i hj => ⟨hi i,hj⟩
  filter_upwards [he 0 A.1, he 0 A.2, he 1 A.1, he 1 A.2] with i hf hg hu hv
  rw [fourth _ hx (ho.strict.positive _ hx)]
  exact sum_bound (coordinate A) hf hg hu hv

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Mode
end
