module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Report
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Choose the depth multiple jointly for the normalization, the
geometry, all the legs and the last-ring separation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration

open Real Filter Finset

variable {J : ℕ} {α β σ ℓ K L θ : ℝ}

/-- The lower bound on the leading projection may be fixed once for
a neighborhood of the stationary law. -/
def Ready (J : ℕ) (α β σ ℓ K L θ : ℝ) : Prop :=
  1 ≤ (J:ℝ) ∧ 2*(1+2*β)+α*σ+1 ≤ θ*J ∧
  ∀ t ≥ ℓ, Width J α β σ t K L

theorem ready (hα : 0 < α) (hβ : 0 ≤ β) (hs : 0 < σ)
    (hℓ : 0 < ℓ) (hk : 0 ≤ K) (hl : 0 ≤ L) (hθ : 0 < θ) :
    ∀ᶠ J : ℕ in atTop, Ready J α β σ ℓ K L θ := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop 1,
    (ht.const_mul_atTop hθ).eventually_ge_atTop (2*(1+2*β)+α*σ+1),
    (ht.const_mul_atTop hℓ).eventually_ge_atTop 2,
    (ht.const_mul_atTop (mul_pos hα hs)).eventually_ge_atTop (2*pairCost K L)]
    with j hj hw hv hu
  refine ⟨hj, hw, fun t h => ⟨hα,hβ,hs,hk,hl,?_,?_⟩⟩
  · exact hv.trans (mul_le_mul h ((le_add_of_nonneg_right zero_le_one).trans
      (Real.add_one_le_exp _)) (Nat.cast_nonneg _) (hℓ.le.trans h))
  rw [neg_mul, Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  linarith only [hu, Real.add_one_le_exp (α*σ*j)]

variable {ι : Type*} {a : ι → ℝ} {l : Filter ι} {b C : ℝ}

/-- Simultaneously admit every leg count and separation allowed by
the graph cutoff, before selecting a Taylor order. -/
theorem prepare (ha : PositiveScale l a) (hb : 1 < b) (C : ℝ)
    (hs : 0 < σ) (hℓ : 0 < ℓ) (hk : 0 ≤ K) (hl : 0 ≤ L) (hθ : 0 < θ) :
    ∀ᶠ D in atTop, ∀ᶠ s in l,
      let j := depth a D s
      Ready j (2*log b/3) (log b+1) σ ℓ K L θ ∧
      (∀ m : ℕ, m ≤ C * window a s → m ≤ j) ∧
      ∀ R, exp (-C * window a s) ≤ R → R ≤ exp (C * window a s) →
        Band j ((b^j)⁻¹/R) (2*log b/3) (log b+1) := by
  have hp := Real.log_pos hb
  have hα : 0 < 2*log b/3 := by positivity
  have hβ : 0 ≤ log b+1 := by positivity
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually_ge_atTop C, eventually_gt_atTop 0,
    (ht.const_mul_atTop (show 0 < log b/3 by positivity)).eventually_ge_atTop C]
    with D hD hd hD'
  have hw := ha.window_top.const_mul_atTop (show (0:ℝ) < D by exact_mod_cast hd)
  have hj : Tendsto (depth a D) l atTop := by
    apply tendsto_atTop.2
    intro m
    filter_upwards [hw.eventually_ge_atTop (m:ℝ)] with s hu
    exact_mod_cast hu.trans (lower_depth a D s)
  filter_upwards [ha.large, hj.eventually (ready hα hβ hs hℓ hk hl hθ)] with s hu hr
  have hn := zero_le_one.trans hu
  have h₁ := (mul_le_mul_of_nonneg_right hD hn).trans (lower_depth a D s)
  have h₂ := mul_le_mul_of_nonneg_right hD' hn
  rw [mul_assoc] at h₂
  have h₃ := h₂.trans (mul_le_mul_of_nonneg_left (lower_depth a D s)
    (show 0 ≤ log b/3 by positivity))
  refine ⟨hr, fun m hm => ?_, fun R h₀ h₄ => band hb ?_ (h₄.trans (Real.exp_le_exp.mpr h₁))⟩
  · exact_mod_cast hm.trans h₁
  · refine le_trans (Real.exp_le_exp.mpr ?_) h₀
    rw [neg_mul, neg_mul, neg_le_neg_iff]
    exact h₃

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Calibration
