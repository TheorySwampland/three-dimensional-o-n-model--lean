module

public import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Result

/-! Summability for the pressure and its convex conjugate on compact temperature ranges. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility

/-- The two dyadic series have a common bound throughout each compact
positive inverse-temperature range intersected with the divergence set. -/
theorem pressure_energy_summability (N : ℕ+) (hN : 2 ≤ N.val)
    (i j : Fin N) (hij : i ≠ j) (K : Set ℝ) (hK : IsCompact K) (hp : K ⊆ Set.Ioi 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ β ∈ K ∩ divergenceSet N,
      ∃ g e : ℝ → ℝ, IsPressurePair β i j g e ∧ DyadicBound g e C := by
  obtain ⟨_,_,_,D,_,_,_,hD,hu⟩ := Pressure.estimates hN hij hK hp
  refine ⟨D,hD,fun β hβ => ?_⟩
  obtain ⟨he,hs,_⟩ := hu β hβ
  exact ⟨_,_,he,hs⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility
end
