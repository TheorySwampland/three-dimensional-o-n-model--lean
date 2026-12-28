module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify.Half

/-!
# Comparison of the two bounds at a small length
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify

open Critical NonGaussian Scaling Filter MeasureTheory Recovery QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.Field.CorrelationFunction
open Stress (magneticExtension_conformal)
open Current.Lattice.Bound (IsLimit)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (IsUnitBumpAt unitBumpTest
  isUnitBumpAt_unitBumpTest)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ c δ s : ℝ}
    {α : ℕ → Spacing} {f g : RealTest} {G : Mixed} {x₀ y₀ : Point 2} {i : Fin 3}

theorem bump_support (hf : IsUnitBumpAt f x₀ δ) : tsupport ⇑f ⊆ Metric.closedBall x₀ δ :=
  closure_minimal hf.support Metric.isClosed_closedBall

theorem bump_mass (hf : IsUnitBumpAt f x₀ δ) : (∫ y, |f y|) = 1 := by
  rw [← hf.mass]
  exact integral_congr_ae (.of_forall fun y => abs_of_nonneg (hf.nonneg y))

private theorem arithmetic {ρ A c Δ u : ℝ} (hρ : 0 < ρ) (hA : 0 < A) (hc : 0 < c)
    (hu : u ≤ 2 * ρ ^ (-2 * Δ))
    {R : ℝ} (hR₀ : 0 ≤ R)
    (hR : R ≤ A * (c / (73728 * A) * ρ ^ (2 + 2 * Δ) * ((ρ ^ 3)⁻¹ * 1 * ((ρ ^ 3)⁻¹ * 1))) +
      c * ρ ^ 2 / (73728 * (ρ ^ (-2 * Δ) * ρ ^ 6))) :
    u * ρ ^ 6 * R < (ρ / 48) ^ 2 * (c / 4) := by
  have hp := Real.rpow_pos_of_pos hρ (-2 * Δ)
  have he : ρ ^ (2 + 2 * Δ) * ρ ^ (-2 * Δ) = ρ ^ 2 := by
    rw [← Real.rpow_add hρ, show 2 + 2 * Δ + -2 * Δ = ((2 : ℕ) : ℝ) by push_cast; ring,
      Real.rpow_natCast]
  have h₁ : u * ρ ^ 6 * R ≤ 2 * ρ ^ (-2 * Δ) * ρ ^ 6 * R := by gcongr
  have h₂ := mul_le_mul_of_nonneg_left hR (show 0 ≤ 2 * ρ ^ (-2 * Δ) * ρ ^ 6 by positivity)
  have h₃ : 2 * ρ ^ (-2 * Δ) * ρ ^ 6 *
      (A * (c / (73728 * A) * ρ ^ (2 + 2 * Δ) * ((ρ ^ 3)⁻¹ * 1 * ((ρ ^ 3)⁻¹ * 1))) +
        c * ρ ^ 2 / (73728 * (ρ ^ (-2 * Δ) * ρ ^ 6))) =
      c / 36864 * (ρ ^ (2 + 2 * Δ) * ρ ^ (-2 * Δ)) + c * ρ ^ 2 / 36864 := by
    field_simp
    ring
  rw [h₃, he] at h₂
  have h₄ : 0 < c * ρ ^ 2 := by positivity
  refine (h₁.trans h₂).trans_lt ?_
  have h₅ : (ρ / 48) ^ 2 * (c / 4) = c * ρ ^ 2 / 9216 := by ring
  rw [h₅]
  have h₆ : c / 36864 * ρ ^ 2 + c * ρ ^ 2 / 36864 = c * ρ ^ 2 / 18432 := by ring
  rw [h₆]
  exact div_lt_div_of_pos_left h₄ (by norm_num) (by norm_num)

/-- No definite sign near a triple whose spins lie above the bond. -/
theorem no_sign (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (hc : CubeRecovery ν S z μ) (h₀ : HasSpinOne (K 4) Δ 0) (hα : Vanishing α)
    (hG : IsLimit ν z α G) (hδ : 0 < δ) (hc₀ : 0 < c) (hs : |s| = 1)
    (hi : ∀ v ∈ near δ x₀ y₀, Function.Injective v)
    (hu : ∀ v ∈ near δ x₀ y₀, 0 < v 1 0 ∧ 0 < v 2 0)
    (hD : ∀ v ∈ near δ x₀ y₀, c ≤ s * skew G i v) : False := by
  let f := unitBumpTest x₀ δ hδ
  let g := unitBumpTest y₀ δ hδ
  have hf : IsUnitBumpAt f x₀ δ := isUnitBumpAt_unitBumpTest _ _ _
  have hg : IsUnitBumpAt g y₀ δ := isUnitBumpAt_unitBumpTest _ _ _
  have h0 : (0 : Point 2) ∈ Metric.closedBall 0 δ := Metric.mem_closedBall_self hδ.le
  have hx0 : x₀ ∈ Metric.closedBall x₀ δ := Metric.mem_closedBall_self hδ.le
  have hy0 : y₀ ∈ Metric.closedBall y₀ δ := Metric.mem_closedBall_self hδ.le
  have hfa : Above f := ⟨hf.hasCompactSupport, fun y hy =>
    (hu ![0, y, y₀] ⟨h0, bump_support hf hy, hy0⟩).1⟩
  have hga : Above g := ⟨hg.hasCompactSupport, fun y hy =>
    (hu ![0, x₀, y] ⟨h0, hx0, bump_support hg hy⟩).2⟩
  have hd : Disjoint (tsupport ⇑f) (tsupport ⇑g) := Set.disjoint_left.mpr fun y h₁ h₂ => by
    have hj := hi ![0, y, y] ⟨h0, bump_support hf h₁, bump_support hg h₂⟩
    exact absurd (hj (show ![0, y, y] 1 = ![0, y, y] 2 from rfl)) (by decide)
  obtain ⟨A, hA, hbound⟩ := response_bound hν hS h.convergence.1 ht hc
  let P : Set (Config 2 2) := {y | y 0 ∈ tsupport ⇑f ∧ y 1 ∈ tsupport ⇑g}
  have hP : IsCompact P := by
    let B : Fin 2 → Set (Point 2) := ![tsupport ⇑f, tsupport ⇑g]
    have he : P = {v : Config 2 2 | ∀ j, v j ∈ B j} := by
      ext v
      simp [P, B, Fin.forall_fin_succ]
    rw [he]
    refine isCompact_pi_infinite fun j => ?_
    fin_cases j
    · exact hf.hasCompactSupport
    · exact hg.hasCompactSupport
  have hvis := visible_small (magneticExtension_conformal hν hS h) h₀ cubeRadius.property hP
    (ε := c / (73728 * A))
    (fun y hy => by
      intro j k he
      fin_cases j <;> fin_cases k
      · rfl
      · exact (Set.disjoint_left.mp hd hy.1 (show y 0 ∈ _ from (show y 0 = y 1 from he) ▸ hy.2)).elim
      · exact (Set.disjoint_left.mp hd hy.1 (show y 0 ∈ _ from (show y 1 = y 0 from he) ▸ hy.2)).elim
      · rfl)
    (fun y hy j => by
      fin_cases j
      · exact hfa.2 _ hy.1
      · exact hga.2 _ hy.2) (by positivity)
  have hsmall : ∀ᶠ ρ : ℝ in 𝓝[>] 0, 3 * ρ ≤ δ := by
    have hl : Tendsto (fun ρ : ℝ => 3 * ρ) (𝓝[>] 0) (𝓝 0) := by
      simpa using ((continuous_const.mul continuous_id).tendsto (0 : ℝ)).mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi 0)) (f := fun ρ : ℝ => 3 * ρ)
    exact hl.eventually_le_const hδ
  obtain ⟨r, hr, hr₁, hr₂⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (hvis.and hsmall)).exists
  let ρ : Spacing := ⟨r, hr⟩
  have hρ : 0 < ρ.val := hr
  let β : ℕ → Spacing := fun k => ⟨(α k).val / ρ.val, div_pos (α k).property hρ⟩
  have hβ : Vanishing β := by
    change Tendsto (fun k => (α k).val / ρ.val) atTop (𝓝 0)
    simpa using Tendsto.div_const (show Tendsto (fun k => (α k).val) atTop (𝓝 0) from hα) ρ.val
  have hαβ (k : ℕ) : (α k).val = ρ.val * (β k).val := (mul_div_cancel₀ _ hρ.ne').symm
  have hreads := crossed_reads (ρ := ρ) hν hS h hfa hga hd
    (ε := c / (73728 * A) * ρ.val ^ (2 + 2 * Δ)) (by positivity) fun y h₁ h₂ => hr₁ y ⟨h₁, h₂⟩
  rw [bump_mass hf, bump_mass hg] at hreads
  have hup := crossed_upper hS h.convergence (hfa.probe ρ) (hga.probe ρ)
  have hη : 0 < c * ρ.val ^ 2 / (73728 * (ρ.val ^ (-2 * Δ) * ρ.val ^ 6)) := by positivity
  have h₁ := (Ratio.tendsto_atBot_of_vanishing hβ).eventually (hbound _ _ hup hreads _ hη)
  have h₂ := single_lower hS hG hα i hi hc₀ hs hD hf hg
  have h₃ : ∀ᶠ k in atTop, 1 / 2 ≤ gridMass (α k) f * gridMass (α k) g := by
    have hm := (tendsto_gridMass hα f).mul (tendsto_gridMass hα g)
    rw [hf.mass, hg.mass, one_mul] at hm
    exact hm.eventually_const_le (by norm_num)
  have hpos := Real.rpow_pos_of_pos hρ (-2 * Δ)
  have h₄ := (unit_ratio hν hS h hβ hα hαβ).eventually_le_const
    (show ρ.val ^ (-2 * Δ) < 2 * ρ.val ^ (-2 * Δ) by linarith)
  have h₅ : ∀ᶠ k in atTop, (β k).val ≤ 1 / 48 := Tendsto.eventually_le_const (by norm_num) hβ
  obtain ⟨k, k₁, k₂, k₃, k₄, k₅⟩ := (h₁.and (h₂.and (h₃.and (h₄.and h₅)))).exists
  have hlow := response_lower (m := c / 4) (i := i) hS (hαβ k) k₅ hf.hasCompactSupport
    hg.hasCompactSupport hs (by positivity) fun x hx => by
      refine le_trans ?_ (k₂ _ (inside_near hr₂ (hαβ k) hx))
      nlinarith
  rw [mul_pow, ← pow_mul] at hlow
  exact hlow.not_gt (arithmetic hρ hA hc₀ k₄ (abs_nonneg _) (k₁ i))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Identify
end
