module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Result

/-! The corrected uniform pressure and dual-energy estimates of the chessboard argument. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility

/-- The pressure gain has a cubic lower bound up to two logarithms.
One logarithm suffices in the upper bound for its convex conjugate. -/
theorem pressure_energy_powers (N : ℕ+) (hN : 2 ≤ N.val)
    (i j : Fin N) (hij : i ≠ j) (K : Set ℝ) (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ c C r : ℝ, 0 < c ∧ 0 < C ∧ r ∈ Set.Ioo (0 : ℝ) 1 ∧ ∀ β ∈ K ∩ divergenceSet N,
      ∃ g e : ℝ → ℝ, IsPressurePair β i j g e ∧
        (∀ μ : ℝ, |μ| ∈ Set.Ioo (0 : ℝ) r →
          c * |μ| ^ 3 / Real.log (1 / |μ|) ^ 2 ≤ g μ) ∧
        (∀ v : ℝ, |v| ∈ Set.Ioo (0 : ℝ) r →
          e v ≤ C * |v| ^ (3 / 2 : ℝ) * Real.log (1 / |v|)) := by
  obtain ⟨c,C,r,_,hc,hC,hr,_,hu⟩ := Pressure.estimates hN hij hK hp
  refine ⟨c,C,r,hc,hC,hr,fun β hβ => ?_⟩
  obtain ⟨he,_,hg,hd⟩ := hu β hβ
  exact ⟨_,_,he,hg,hd⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility
end
