module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Word.Transfer.Spectrum

/-! Polarization and restoration of the means in the half-plane interpolation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
namespace Transfer

open QFTInfra.LatticeMaximalCorrelation MeasureTheory

variable (n : Normal) {S : Type} [MeasurableSpace S] {μ : Measure (Configuration S)}
  [IsProbabilityMeasure μ] {A B : Set Site} {k : ℤ} {F G : Configuration S → ℝ}

/-- Uncentered reflected correlation at level `k`. -/
def reflect (μ : Measure (Configuration S)) (k : ℤ) (F G : Configuration S → ℝ) : ℝ :=
  ∫ ω, F ω * G (ω ∘ n.mirror k) ∂μ

private theorem pair_eq (hμ : IsReflectionPositiveState μ)
    (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) (j : ℕ) :
    n.pair μ k F G j =
      reflect n μ (k - j) F G - (∫ ω, F ω ∂μ) * (∫ ω, G ω ∂μ) := by
  have hθ := n.mirror_preserving hμ (k - j)
  have he : (∫ ω, G (ω ∘ n.mirror (k - j)) ∂μ) = ∫ ω, G ω ∂μ := by
    rw [← integral_map hθ.measurable.aemeasurable, hθ.map_eq]
    rw [hθ.map_eq]
    exact hG.memLp.aestronglyMeasurable
  have h' : MemLp (fun ω => G (ω ∘ n.mirror (k - j))) 2 μ :=
    hG.memLp.comp_measurePreserving hθ
  rw [Normal.pair, ProbabilityTheory.covariance_eq_sub hF.memLp h', he]
  rfl

/-- For two local blocks on the same side the analytic bound uses just the two
reflected squares. In particular it does not involve the pointwise sizes of the blocks. -/
theorem mixed (hμ : IsReflectionPositiveState μ)
    (hA : A.Finite) (hB : B.Finite) (hAs : A ⊆ {x | k ≤ n.ht x})
    (hBs : B ⊆ {x | k ≤ n.ht x}) (hF : IsLocalL2 μ A F) (hG : IsLocalL2 μ B G) :
    ∃ P : ℂ → ℂ, (∀ z : ℂ, 0 < z.re → DifferentiableAt ℂ P z) ∧
      (∀ z : ℂ, 0 < z.re → ‖P z‖ ≤ (reflect n μ k F F + reflect n μ k G G) / 2) ∧
      ∀ j : ℕ, 0 < j → P j = (reflect n μ (k - j) F G : ℂ) := by
  have aux (t : ℝ) := diagonal n hμ (hA.union hB) (Set.union_subset hAs hBs)
    (((hF.mono Set.subset_union_left).smul t).add (hG.mono Set.subset_union_right))
  obtain ⟨U, hU, bU, eU⟩ := aux 1
  obtain ⟨V, hV, bV, eV⟩ := aux (-1)
  let u := ∫ ω, F ω ∂μ
  let v := ∫ ω, G ω ∂μ
  refine ⟨fun z => (U z - V z) / 4 + ((u * v : ℝ) : ℂ),
    fun z hz => (((hU z hz).sub (hV z hz)).div_const 4).add_const _, ?_, ?_⟩
  · intro z hz
    refine (norm_add_le _ _).trans ?_
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs]
    norm_num
    have h₁ := (norm_sub_le (U z) (V z)).trans (add_le_add (bU z hz) (bV z hz))
    rw [n.pair_smul_add_self hμ k hF.memLp hG.memLp,
      n.pair_smul_add_self hμ k hF.memLp hG.memLp,
      pair_eq n hμ hF hF, pair_eq n hμ hG hG, Nat.cast_zero, sub_zero] at h₁
    have h₂ : |u * v| ≤ (u * u + v * v) / 2 :=
      abs_le.mpr ⟨by linarith [sq_nonneg (u + v)], by linarith [sq_nonneg (u - v)]⟩
    rw [abs_mul] at h₂
    dsimp [u, v] at h₂ ⊢
    linarith
  · intro j hj
    dsimp only
    rw [eU j hj, eV j hj, n.pair_smul_add_self hμ k hF.memLp hG.memLp,
      n.pair_smul_add_self hμ k hF.memLp hG.memLp, pair_eq n hμ hF hG]
    dsimp [u, v]
    push_cast
    ring

end Transfer

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
