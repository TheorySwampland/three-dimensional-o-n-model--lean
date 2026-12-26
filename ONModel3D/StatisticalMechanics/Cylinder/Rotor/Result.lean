module

public import ONModel3D.StatisticalMechanics.Cylinder.Rotor.Orbital
public import ONModel3D.StatisticalMechanics.Cylinder.Rank.Scale

/-! Uniform Gaussian rotation estimate for the growing internal
degrees in doubling/oscillator.md (9). The bound is in vector norm
and applies in particular after orthogonal compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor

open Finset Filter MeasureTheory ProbabilityTheory
open scoped Topology InnerProductSpace

variable {N d L : ℕ+} {R : Action N d} {r : ℕ} {ρ c C B ε : ℝ}

open scoped NNReal

variable {v : ℝ≥0} {K t : ℝ}

theorem budget_zero (N : ℕ+) (v : ℝ≥0) (K C : ℝ) :
    Tendsto (fun L : ℕ+ => budget N L v K C) atTop (𝓝 0) := by
  have hl : Tendsto (fun L : ℕ+ => (L.val:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp tendsto_PNat_val_atTop_atTop
  have hs := Real.tendsto_sqrt_atTop.comp hl
  have h₁ : Tendsto (fun L : ℕ+ => 4 * K^2 / Real.sqrt L.val) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hs
  have h₂ : Tendsto (fun L : ℕ+ => C / L.val) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hl
  simpa only [budget, defect, loss, zero_mul, mul_zero, add_zero] using
    (((h₁.mul_const (firstMoment v)).const_mul ((v:ℝ) * ((order N).length:ℝ)^2)).add
      (h₂.const_mul (v:ℝ)))

theorem bounded (hR : IsType R) (hc : HasCasimir R c)
    (hD : DegreeLE R (B * Real.sqrt L.val)) (hB : 0 ≤ B) :
    Bounded hR L (Real.sqrt (B * ((N.val:ℝ) + B))) := by
  apply Y_norm hR hc (Real.sqrt_nonneg _)
  rw [Real.sq_sqrt (by positivity)]
  exact Rank.casimir_scale hR hc hD hB

theorem limit (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d) (hR : IsType R),
      DegreeLE R (B * Real.sqrt L.val) → ∀ c : ℝ, HasCasimir R c →
        ∀ v : Carrier d, Stable hR C v →
          ‖(∫ a, R (turn L a) v ∂law N r ρ) - Real.exp (-(r:ℝ) * shift ρ c L) • v‖ ≤ ε * ‖v‖ := by
  let K := Real.sqrt (B * ((N.val:ℝ) + B))
  filter_upwards [(budget_zero N ((r:ℝ)/ρ).toNNReal K C).eventually (gt_mem_nhds hε)]
    with L hL d R hR hD c hc x hx
  refine (estimate (bounded hR hc hD hB.le) hr hρ hc hC hx).trans ?_
  exact mul_le_mul_of_nonneg_right (le_of_lt hL) (norm_nonneg _)

theorem uniform (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hC : 0 ≤ C) (hε : 0 < ε) :
    Uniformly N B fun L _ R c _ =>
      ∀ (hR : IsType R) (x : Carrier _), Stable hR C x →
        ‖(∫ a, R (turn L a) x ∂law N r ρ) - Real.exp (-(r:ℝ) * shift ρ c L) • x‖ ≤ ε * ‖x‖ := by
  filter_upwards [limit N hρ hr hB hC hε] with L hL _ d R hR hD c hc _ _ _ x hx
  exact hL d R hR hD c hc x hx

theorem compression (N : ℕ+) (hρ : 0 < ρ) (hr : 0 < r) (hB : 0 < B) (hC : 0 ≤ C) (hε : 0 < ε) :
    ∀ᶠ L : ℕ+ in atTop, ∀ (d : ℕ+) (R : Action N d) (hR : IsType R),
      DegreeLE R (B * Real.sqrt L.val) → ∀ c : ℝ, HasCasimir R c →
        ∀ A : Module.End ℂ (Carrier d), (∀ x ∈ LinearMap.range A, Stable hR C x) →
          ‖LinearMap.toContinuousLinearMap
            (orbital L r ρ R * A - (Real.exp (-(r:ℝ) * shift ρ c L) : ℂ) • A)‖ ≤
            ε * ‖LinearMap.toContinuousLinearMap A‖ := by
  filter_upwards [limit N hρ hr hB hC hε] with L hL d R hR hD c hc A hA
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x => ?_
  have hu := hL d R hR hD c hc (A x) (hA _ ⟨x, rfl⟩)
  rw [← orbital_apply hR, ← Complex.coe_smul] at hu
  rw [mul_assoc]
  exact hu.trans (mul_le_mul_of_nonneg_left
    ((LinearMap.toContinuousLinearMap A).le_opNorm x) hε.le)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Rotor
end
