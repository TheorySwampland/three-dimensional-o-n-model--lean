module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace.Maximum

/-! Two arbitrary sites of an even prism. Each endpoint
multiplier contributes at most its own supremum norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace

open MeasureTheory PhaseDiagram LeeYang
open Large.Spectrum (Mirror)
open scoped ComplexConjugate

open Large (prismMap)

variable {N : ℕ+} {T : Type} [Fintype T]
  {n M : ℕ} [NeZero n] [NeZero M]

def Inserts (x y : T) (W : (T → Spin N) → ℂ) (B : ℝ) : Prop :=
  ∀ ⦃f g : Spin N → ℂ⦄, Continuous f → Continuous g → (∀ s, ‖f s‖ ≤ 1) → (∀ s, ‖g s‖ ≤ 1) →
    ‖∫ σ, f (σ x) * g (σ y) * W σ ∂prior T N‖ ≤ B

theorem normalize {A : ℝ} {f : Spin N → ℂ} (ha : 0 ≤ A)
    (hf : Continuous f) (hF : ∀ s, ‖f s‖ ≤ A) :
    ∃ f' : Spin N → ℂ, Continuous f' ∧ (∀ s, ‖f' s‖ ≤ 1) ∧ ∀ s, f s = (A : ℂ) * f' s := by
  rcases ha.eq_or_lt with rfl | ha
  · refine ⟨fun _ => 0, continuous_const, fun _ => by simp, fun s => ?_⟩
    rw [norm_le_zero_iff.mp (hF s), mul_zero]
  · refine ⟨fun s => f s / A, hf.div_const _, fun s => ?_, fun s => ?_⟩
    · rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos ha, div_le_one ha]
      exact hF s
    · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr ha.ne')]

theorem Inserts.bound {x y : T} {W : (T → Spin N) → ℂ} {B : ℝ}
    (h : Inserts x y W B) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {f g : Spin N → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ s, ‖f s‖ ≤ a) (hG : ∀ s, ‖g s‖ ≤ b) :
    ‖∫ σ, f (σ x) * g (σ y) * W σ ∂prior T N‖ ≤ a * b * B := by
  obtain ⟨f', hf', hF', hf1⟩ := normalize ha hf hF
  obtain ⟨g', hg', hG', hg1⟩ := normalize hb hg hG
  have hfg (σ : T → Spin N) : f (σ x) * g (σ y) * W σ =
      (↑(a * b) : ℂ) * (f' (σ x) * g' (σ y) * W σ) := by
    rw [hf1, hg1, Complex.ofReal_mul]
    ring
  simp only [hfg, integral_const_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg ha, abs_of_nonneg hb]
  exact mul_le_mul_of_nonneg_left (h hf' hg' hF' hG') (mul_nonneg ha hb)

theorem inserts (i j : Fin N) (β t : ℝ) (hn : Even n) (x y : ZMod n × ZMod M × ZMod M) :
    Inserts x y (weight β (prismMap n M) i j t) (Z β (prismMap n M) i j t) := by
  intro f g hf hg hF hG
  have hg' : Continuous fun s => conj (g s) := Complex.continuous_conj.comp hg
  have h := read_le β i j t (prism_hasMirrors hn) x y hf hg' hF
    (by simpa only [Complex.norm_conj] using hG)
  simpa only [read, starRingEnd_self_apply] using h

theorem single (i j : Fin N) (β t : ℝ) (hn : Even n)
    (x y : ZMod n × ZMod M × ZMod M) {f g : Spin N → ℂ} (hf : Continuous f) (hg : Continuous g)
    (hF : ∀ s, ‖f s‖ ≤ 1) (hG : ∀ s, ‖g s‖ ≤ 1) :
    ‖∫ σ, f (σ x) * g (σ y) * weight β (prismMap n M) i j t σ ∂prior _ N‖ ≤
       Z β (prismMap n M) i j t :=
  inserts i j β t hn x y hf hg hF hG

theorem insertion (i j : Fin N) (β t : ℝ) (hn : Even n)
    (x y : ZMod n × ZMod M × ZMod M) (f g : C(Spin N,ℂ)) :
    ‖∫ σ, f (σ x) * g (σ y) * weight β (prismMap n M) i j t σ ∂prior _ N‖ ≤
       ‖f‖ * ‖g‖ * Z β (prismMap n M) i j t :=
  (inserts i j β t hn x y).bound (norm_nonneg f) (norm_nonneg g)
    f.continuous g.continuous f.norm_coe_le_norm g.norm_coe_le_norm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Trace
end
