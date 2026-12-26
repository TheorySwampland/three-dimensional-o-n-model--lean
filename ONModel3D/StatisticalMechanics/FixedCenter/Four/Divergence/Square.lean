module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence.Derivative

/-! Twice integrating by parts leaves the weighted squared Hessian in
anisotropy/virtual.md (7). No decay hypothesis is needed on the coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence

open MeasureTheory Elliptic
open scoped ContDiff

variable {ι : Type} [Fintype ι] [DecidableEq ι] {f q ψ : (ι → ℝ) → ℝ}

omit [Fintype ι] [DecidableEq ι] in
theorem compact_square (hf : HasCompactSupport f) : HasCompactSupport (fun x => f x ^ 2) := by
  simp only [sq]
  exact hf.mul_left

theorem square_integrable (hq : Continuous q) (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (i j : ι) :
    Integrable (fun x => q x * D j (D i ψ) x ^ 2) := by
  have h := smooth_D (smooth_D hψ i) j
  exact (hq.mul (h.continuous.pow 2)).integrable_of_hasCompactSupport
    (compact_square (compact_D (compact_D hk i) j)).mul_left

theorem integral_term (hq : ContDiff ℝ 2 q) (hψ : ContDiff ℝ ∞ ψ)
    (hk : HasCompactSupport ψ) (i j : ι) :
    Integrable (term q i j ψ) ∧
      ∫ x, term q i j ψ x = ∫ x, q x * D j (D i ψ) x ^ 2 := by
  let U (y : ι → ℝ) := D j q y * D j ψ y * D i ψ y
  let V (y : ι → ℝ) := q y * D j (D j ψ) y * D i ψ y
  let W (y : ι → ℝ) := q y * D i (D j ψ) y * D i ψ y
  have hq₁ : ContDiff ℝ 1 q := hq.of_le (by norm_num)
  have h₁ := c1 (smooth_D hψ i)
  have h₂ := smooth_D hψ j
  have hU : ContDiff ℝ 1 U := ((D_c1 hq j).mul (c1 h₂)).mul h₁
  have hV : ContDiff ℝ 1 V := (hq₁.mul (c1 (smooth_D h₂ j))).mul h₁
  have hW : ContDiff ℝ 1 W := (hq₁.mul (c1 (smooth_D h₂ i))).mul h₁
  have kU : HasCompactSupport U := (compact_D hk i).mul_left
  have kV : HasCompactSupport V := (compact_D hk i).mul_left
  have kW : HasCompactSupport W := (compact_D hk i).mul_left
  have iu : Integrable (D i U) :=
    (continuous_D hU i).integrable_of_hasCompactSupport (compact_D kU i)
  have iv : Integrable (D i V) :=
    (continuous_D hV i).integrable_of_hasCompactSupport (compact_D kV i)
  have iw : Integrable (D j W) :=
    (continuous_D hW j).integrable_of_hasCompactSupport (compact_D kW j)
  have iz := square_integrable hq.continuous hψ hk i j
  have he : term q i j ψ = fun x =>
      D i U x + D i V x - D j W x + q x * D j (D i ψ) x ^ 2 :=
    funext (term_eq hq hψ i j)
  rw [he]
  refine ⟨((iu.add iv).sub iw).add iz, ?_⟩
  have i₁ : Integrable fun x => D i U x + D i V x := iu.add iv
  have i₂ : Integrable fun x => D i U x + D i V x - D j W x := i₁.sub iw
  dsimp only
  rw [integral_add i₂ iz, integral_sub i₁ iw,
    integral_add iu iv, integral_D hU kU, integral_D hV kV, integral_D hW kW]
  simp

variable {μ : Measure (ι → ℝ)} {ρ : (ι → ℝ) → ℝ} {A : ι → (ι → ℝ) → ℝ}
  {Q : ι → ι → (ι → ℝ) → ℝ}

theorem hessian_le (hμ : Density μ ρ) (ha : ∀ i, ContDiff ℝ 1 (A i))
    (hq : ∀ i j, ContDiff ℝ 2 (Q i j)) (hψ : ContDiff ℝ ∞ ψ) (hk : HasCompactSupport ψ)
    (hL : ∀ x, ∑ i, ∑ j, term (Q i j) i j ψ x ≤ ρ x * L ρ A ψ x ^ 2) :
    ∑ i, ∑ j, (∫ x, Q i j x * D j (D i ψ) x ^ 2) ≤ ∫ x, L ρ A ψ x ^ 2 ∂μ := by
  have ht (i j : ι) := integral_term (hq i j) hψ hk i j
  have hi (i : ι) : Integrable (fun x => ∑ j, term (Q i j) i j ψ x) :=
    integrable_finsetSum _ fun j _ => (ht i j).1
  have h₁ : Integrable (fun x => ∑ i, ∑ j, term (Q i j) i j ψ x) :=
    integrable_finsetSum _ fun i _ => hi i
  have h₂ : Integrable (fun x => ρ x * L ρ A ψ x ^ 2) :=
    (hμ.continuous.mul ((continuous_L hμ.continuous hμ.pos ha hψ).pow 2)).integrable_of_hasCompactSupport
      (compact_square (compact_L ρ A hk)).mul_left
  rw [hμ.integral]
  refine le_trans (le_of_eq ?_) (integral_mono h₁ h₂ hL)
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (ht i j).1]
  exact Finset.sum_congr rfl fun j _ => (ht i j).2.symm

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Divergence
end
