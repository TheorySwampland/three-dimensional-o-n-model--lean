module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Order

/-! # Moments after centering at a fixed plan -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology

open scoped ENNReal

variable {I : Type} [Fintype I] {T : Table I} {ν μ : Law}
    {r p : ℕ} {a B M : ℝ}

theorem centered_lp_of {X : Observable} {C : ℝ} (hp : 1 ≤ p)
    (hν : MemLp X p ν.toMeasure ∧ lpNorm X p ν.toMeasure ≤ C)
    (hμ : MemLp X p μ.toMeasure ∧ lpNorm X p μ.toMeasure ≤ C) :
    MemLp (centered ν X) p μ.toMeasure ∧ lpNorm (centered ν X) p μ.toMeasure ≤ 2 * C := by
  let b := ∫ σ, X σ ∂ν.toMeasure
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have h₀ : (p : ℝ≥0∞) ≠ 0 := (zero_lt_one.trans_le hp').ne'
  obtain ⟨hX, hX'⟩ := hμ
  obtain ⟨hY, hY'⟩ := hν
  have he : ‖b‖ ≤ lpNorm X p ν.toMeasure := by
    refine (norm_integral_le_integral_norm X).trans ?_
    rw [← lpNorm_one_eq_integral_norm hY.aestronglyMeasurable, ← toReal_eLpNorm,
      ← toReal_eLpNorm]
    exact ENNReal.toReal_mono hY.eLpNorm_ne_top (eLpNorm_le_eLpNorm_of_exponent_le hp')
  refine ⟨hX.sub (memLp_const b), (lpNorm_sub_le (g := fun _ => b) hX hp').trans ?_⟩
  rw [two_mul, lpNorm_const' h₀ (by simp), probReal_univ, Real.one_rpow, mul_one]
  exact add_le_add hX' (he.trans hY')

theorem Regular.centered_lp (hT : Regular ν r a B T)
    (ha : 0 < a) (hB : 1 ≤ B) (hM : 1 ≤ M)
    (hp : 1 ≤ p) (hμ : Input ν r μ) (c : Part) :
    MemLp (centered ν (root ν M c T)) p μ.toMeasure ∧
      lpNorm (centered ν (root ν M c T)) p μ.toMeasure ≤
        2 * cost a B M I (powerPrice a B p) :=
  centered_lp_of hp (hT.root_lp ha hB hM hp (Or.inl rfl) c) (hT.root_lp ha hB hM hp hμ c)

/-- A bound uniform over the public design gives the same moment for a
randomly selected root, including designs with a random number of windows. -/
theorem joint_moment {Ω : Type*} [MeasurableSpace Ω] {π : Measure Ω}
    [IsProbabilityMeasure π] {F : Ω → Observable} {C : ℝ}
    (hp : 1 ≤ p) (hC : 0 ≤ C)
    (hm : Measurable fun x : Ω × SpinConfiguration 2 => F x.1 x.2)
    (hb : ∀ ω, MemLp (F ω) p μ.toMeasure ∧ lpNorm (F ω) p μ.toMeasure ≤ C) :
    MemLp (fun x : Ω × SpinConfiguration 2 => F x.1 x.2) p (π.prod μ.toMeasure) ∧
      lpNorm (fun x : Ω × SpinConfiguration 2 => F x.1 x.2) p (π.prod μ.toMeasure) ≤ C := by
  let G := fun x : Ω × SpinConfiguration 2 => ‖F x.1 x.2‖ ^ p
  have hg : Measurable G := hm.norm.pow_const p
  have hn : (p : ℝ≥0∞) ≠ 0 := by exact_mod_cast (show p ≠ 0 by omega)
  have ht : (p : ℝ≥0∞) ≠ ∞ := by simp
  have he (ω) : (∫ σ, G (ω, σ) ∂μ.toMeasure) ≤ C ^ p := by
    have hl := pow_le_pow_left₀ lpNorm_nonneg (hb ω).2 p
    rw [lpNorm_eq_integral_norm_rpow_toReal hn ht (hb ω).1.aestronglyMeasurable,
      ENNReal.toReal_natCast] at hl
    simp only [Real.rpow_natCast] at hl
    rw [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => by positivity) (by omega)] at hl
    exact hl
  have hi : Integrable G (π.prod μ.toMeasure) := by
    refine (integrable_prod_iff hg.aestronglyMeasurable).mpr
      ⟨.of_forall fun ω => (hb ω).1.integrable_norm_pow', ?_⟩
    refine Integrable.of_bound hg.norm.stronglyMeasurable.integral_prod_right'.aestronglyMeasurable
      (C ^ p) (.of_forall fun ω => ?_)
    have hn' (σ) : ‖G (ω, σ)‖ = G (ω, σ) :=
      Real.norm_of_nonneg (by unfold G; positivity)
    rw [Real.norm_of_nonneg (integral_nonneg fun _ => norm_nonneg _)]
    simp only [hn']
    exact he ω
  have hs : (∫ x, G x ∂π.prod μ.toMeasure) ≤ C ^ p := by
    rw [integral_prod G hi]
    exact (integral_mono hi.integral_prod_left (integrable_const (C ^ p)) he).trans_eq
      (by rw [integral_const, probReal_univ, one_smul])
  rw [← integrable_norm_rpow_iff hm.aestronglyMeasurable hn ht,
    lpNorm_eq_integral_norm_rpow_toReal hn ht hm.aestronglyMeasurable]
  simp only [ENNReal.toReal_natCast, Real.rpow_natCast]
  exact ⟨hi, (Real.rpow_le_rpow (integral_nonneg fun _ => by unfold G; positivity)
    hs (by positivity)).trans_eq (Real.pow_rpow_inv_natCast hC (by omega))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Grid
end
