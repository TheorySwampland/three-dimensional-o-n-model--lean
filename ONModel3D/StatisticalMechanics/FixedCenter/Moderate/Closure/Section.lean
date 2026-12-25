module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Statement
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure.Iterate
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Result
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Charge.Rate
public import ONModel3D.StatisticalMechanics.Prism.SamplingCriterion

/-! The free cubes at zero magnetization once the recursion between two rotations
is known, moderate.md, section 8, item 4. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure

open Filter PhaseDiagram
open Large (rate side bulkRate RateBounded dvd_side)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {i j : Fin N}

theorem tendsto_bulk {K : ℝ} (hb : RateBounded β i j K) (h : RateStep β i j) :
    Tendsto (fun s : ℝ => s * bulkRate β i j (Real.exp (-s))) atTop (𝓝 0) := by
  obtain ⟨ρ, b, δ, C, t₀, hρ, hρb, hb1, hδ, -, ht₀, hs⟩ := h
  exact tendsto_mul hρ.le hρb hb1 hδ ht₀ (fun t => hb.bulk_nonneg) (fun t => hb.bulk_le) hs

/-- Every large half-width has a section which is a multiple of its full width
and whose pressure increase is small compared to the reciprocal logarithm. -/
theorem exists_section {K : ℝ} (hb : RateBounded β i j K) (h : RateStep β i j)
    {ε : ℝ} (hε : 0 < ε) : ∀ᶠ L : ℕ in atTop, ∃ (M : ℕ) (_ : NeZero M), 2 * L + 1 ∣ M ∧
      rate β i j M ((L : ℝ)^(-(1/4) : ℝ)) * Real.log L ≤ ε := by
  have hl : Tendsto (fun L : ℕ => Real.log (L : ℝ) / 4) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const (by norm_num)
  have ht := (tendsto_bulk hb h).comp hl
  filter_upwards [ht.eventually (gt_mem_nhds (show 0 < ε / 8 by positivity)),
    eventually_ge_atTop 2] with L hL h2
  have h0 : (0 : ℝ) < L := by exact_mod_cast (by omega : 0 < L)
  have h1 : (1 : ℝ) ≤ L := by exact_mod_cast (by omega : 1 ≤ L)
  let μ := (L : ℝ)^(-(1/4) : ℝ)
  have hμ : 0 < μ := Real.rpow_pos_of_pos h0 _
  have hμ1 : μ ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos h1 (by norm_num)
  have he : Real.exp (-(Real.log L / 4)) = μ := by
    unfold μ
    rw [Real.rpow_def_of_pos h0]
    congr 1
    ring
  have hlog : 0 < Real.log L := Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  simp only [Function.comp_apply, he] at hL
  have hup : ∀ᶠ k in atTop, rate β i j (side k) μ <
      bulkRate β i j μ + ε / (2 * Real.log L) :=
    eventually_lt_of_limsup_lt (lt_add_of_pos_right _ (by positivity)) (hb.isBounded hμ hμ1)
  obtain ⟨k, hk, hd⟩ := (hup.and (dvd_side (show 0 < 2 * L + 1 by omega))).exists
  refine ⟨side k, inferInstance, (Nat.dvd_mul_left _ 2).trans hd, ?_⟩
  have h9 := mul_le_mul_of_nonneg_right hk.le hlog.le
  have h10 : ε / (2 * Real.log L) * Real.log L = ε / 2 := by field_simp
  rw [add_mul, h10] at h9
  exact h9.trans (by linarith only [hL])

/-- The recursion between two rotations determines the free cubes at zero magnetization. -/
theorem free_of_step (hβ : 0 < β) (hz : spontaneousMagnetization N β = 0) (hij : i ≠ j)
    (h : RateStep β i j) : IsFreeBoundaryState β (isotropicState N β) :=
  Prism.free_of_secant (k := 0) hβ hz (Large.Cylinder.rate_of_section hij hβ
    (Large.Charge.hasRate hβ.le hij) (Large.Charge.rateBounded hβ.le hij)
    (fun _ hε => exists_section (Large.Charge.rateBounded hβ.le hij) h hε) 0)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Closure
end
