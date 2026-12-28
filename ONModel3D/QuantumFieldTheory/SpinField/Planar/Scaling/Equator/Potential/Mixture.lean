module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Angle
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Control the untruncated power average in the prescribed order
of limits. The integrable envelope is used only at a fixed angle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential

open Filter MeasureTheory Set
open scoped Topology

variable {M U : ℝ → ℝ → ℝ → ℝ} {B : ℝ} {ρ : Measure ℝ} [IsProbabilityMeasure ρ]

/-- Average the sector mean over smaller relative apertures. The
power-law density is one possible choice of probability measure. -/
def mixture (M : ℝ → ℝ → ℝ → ℝ) (ρ : Measure ℝ) (b x y : ℝ) : ℝ :=
  ∫ z, M (b * z) x y ∂ρ

/-- The integrable bound is needed for a single fixed outer angle
at a time. In particular, it can grow as that angle decreases. -/
structure Inner (M : ℝ → ℝ → ℝ → ℝ) (ρ : Measure ℝ) (B : ℝ) : Prop where
  support : ∀ᵐ z ∂ρ, z ∈ Ioc 0 1
  integrable : ∀ b ∈ Ioc 0 B, ∀ x y, Integrable (fun z => M (b * z) x y) ρ
  local_bound : ∀ b ∈ Ioc 0 B, ∀ A : ℝ, ∃ g : ℝ → ℝ, Integrable g ρ ∧
    ∀ᶠ t in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      ∀ᵐ z ∂ρ, M b (t + x) (t + y) - M (b * z) (t + x) (t + y) ≤ g z

private theorem average_upper {F : ℕ → ℝ → ℝ} {g : ℝ → ℝ} {c ε : ℝ}
    (hc : 0 ≤ c) (he : c < ε) (hg : Integrable g ρ)
    (hi : ∀ i, Integrable (F i) ρ)
    (hu : ∀ᶠ i in atTop, ∀ᵐ z ∂ρ, F i z ≤ g z)
    (hl : ∀ᵐ z ∂ρ, ∀ᶠ i in atTop, F i z ≤ c) :
    ∀ᶠ i in atTop, (∫ z, F i z ∂ρ) < ε := by
  let Q i z := max (F i z) c
  have hi' (i : ℕ) : Integrable (Q i) ρ := (hi i).sup (integrable_const c)
  have hlim : Tendsto (fun i => ∫ z, Q i z ∂ρ) atTop (𝓝 (∫ _ : ℝ, c ∂ρ)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun z => max (g z) c)
      (.of_forall fun i => (hi' i).1) ?_ (hg.sup (integrable_const c)) ?_
    · filter_upwards [hu] with i hui
      filter_upwards [hui] with z hz
      rw [Real.norm_of_nonneg (hc.trans (le_max_right _ _))]
      exact max_le_max hz le_rfl
    · filter_upwards [hl] with z hz
      exact tendsto_const_nhds.congr' (hz.mono fun _ h => (max_eq_right h).symm)
  simp only [integral_const, probReal_univ, one_smul] at hlim
  filter_upwards [hlim.eventually_lt_const he] with i hiε
  exact (integral_mono (hi i) (hi' i) (fun _ => le_max_left _ _)).trans_lt hiε

namespace Sector

variable {t d b : ℕ → ℝ} {f : ℝ → ℝ} {u A ε : ℝ}

private theorem gap (h : Sector M U B) (hi : Inner M ρ B) (hu : u ∈ Ioc 0 B)
    (ht : Tendsto t atTop atTop) (hd : Tendsto d atTop (𝓝[>] 0))
    (hr : Reads (M ∘ d) t f) (he : 0 < ε)
    (hv : ∀ᶠ i in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      |M u (t i + x) (t i + y) - (f x + f y) / 2| < ε / 4) :
    ∀ᶠ i in atTop, ∀ x y : ℝ, |x| ≤ A → |y| ≤ A →
      M u (t i + x) (t i + y) - mixture M ρ u (t i + x) (t i + y) < ε := by
  by_contra hn
  obtain ⟨σ, hσ, hs⟩ := exists_seq_forall_of_frequently (not_eventually.mp hn)
  simp only [not_forall, not_lt] at hs
  choose x y hx hy hbad using hs
  let X i := t (σ i) + x i
  let Y i := t (σ i) + y i
  let F i z := M u (X i) (Y i) - M (u * z) (X i) (Y i)
  obtain ⟨g, hg, hg'⟩ := hi.local_bound _ hu A
  have hint (i : ℕ) : Integrable (F i) ρ :=
    (integrable_const _).sub (hi.integrable u hu (X i) (Y i))
  have hbd : ∀ᶠ i in atTop, ∀ᵐ z ∂ρ, F i z ≤ g z :=
    ((ht.comp hσ).eventually hg').mono fun i hi' => hi' _ _ (hx i) (hy i)
  have hlim : ∀ᵐ z ∂ρ, ∀ᶠ i in atTop, F i z ≤ ε / 2 := by
    filter_upwards [hi.support] with z hz
    have huz := mul_pos hu.1 hz.1
    obtain ⟨k, hk, hp, hkz⟩ := ((hr A (ε/4) (by linarith only [he])).and
      ((hd.eventually self_mem_nhdsWithin).and
      ((hd.mono_right nhdsWithin_le_nhds).eventually_le_const huz))).exists
    have hB := (mul_le_of_le_one_right hu.1.le hz.2).trans hu.2
    filter_upwards [hσ.eventually hv, hσ.eventually hk] with i hi₁ hi₂
    have hh := (abs_lt.mp (hi₁ _ _ (hx i) (hy i))).2
    have hl := (abs_lt.mp (hi₂ _ _ (hx i) (hy i))).1
    have hc := h.order (X i) (Y i) ⟨hp, hkz.trans hB⟩ ⟨huz, hB⟩ hkz
    simp only [F, X, Y, Function.comp_apply] at hc hl ⊢
    linarith only [hh, hl, hc]
  obtain ⟨i, hi'⟩ := (average_upper (half_pos he).le (half_lt_self he) hg hint hbd hlim).exists
  unfold F at hi'
  rw [integral_sub (integrable_const _) (hi.integrable _ hu _ _),
    integral_const, probReal_univ, one_smul] at hi'
  exact (hbad i).not_gt hi'

/-- Shrinking the inner angle under an arbitrary fixed probability
measure preserves the limit. No common lower cut on the relative
aperture is imposed. -/
theorem average (h : Sector M U B) (hi : Inner M ρ B)
    (ht : Tendsto t atTop atTop) (hb : Tendsto b atTop (𝓝[>] 0))
    (hd : Tendsto d atTop (𝓝[>] 0)) (hr : Reads (M ∘ b) t f) :
    Reads (mixture M ρ ∘ d) t f := by
  intro R ε he
  have hp : 0 < ε / 2 / 4 := by linarith only [he]
  filter_upwards [h.change_aperture hb hd hr R _ hp, hd.eventually self_mem_nhdsWithin,
    (hd.mono_right nhdsWithin_le_nhds).eventually_le_const h.positive] with k hk hk₀ hkB
  have huv : d k ∈ Ioc 0 B := ⟨hk₀, hkB⟩
  filter_upwards [hk, h.gap hi huv ht hb hr (half_pos he) hk] with i hi' hsmall x y hx hy
  have hupper : mixture M ρ (d k) (t i + x) (t i + y) ≤ M (d k) (t i + x) (t i + y) := by
    have hh := integral_mono_ae (hi.integrable _ huv (t i + x) (t i + y))
      (integrable_const (M (d k) (t i + x) (t i + y))) (hi.support.mono fun z hz =>
        h.order _ _ ⟨mul_pos huv.1 hz.1, (mul_le_of_le_one_right huv.1.le hz.2).trans hkB⟩
          huv (mul_le_of_le_one_right huv.1.le hz.2))
    simpa only [integral_const, probReal_univ, one_smul, mixture] using hh
  have hh := abs_lt.mp (hi' x y hx hy)
  simp only [Function.comp_apply] at hh ⊢
  exact abs_lt.mpr ⟨by linarith only [hh.1, hsmall x y hx hy, he],
    by linarith only [hh.2, hupper, he]⟩

end Sector

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential
end
