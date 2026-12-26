module

public import ONModel3D.StatisticalMechanics.Susceptibility.Root.Interval
import ONModel3D.StatisticalMechanics.Susceptibility.Pressure.Result

/-! Uniformity of the half-power lower bound on compact subsets of the
positive inverse temperatures, restricted to divergent susceptibility. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Root

theorem lower {N : ℕ+} (hN : 3 ≤ N.val) {i j k : Fin N}
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) {K : Set ℝ} (hK : IsCompact K)
    (hp : K ⊆ Set.Ioi 0) :
    ∃ c : ℝ, 0 < c ∧ ∀ β ∈ K ∩ divergenceSet N, ∀ h ∈ Set.Ioc (0 : ℝ) 1,
      c * h ^ (1/2 : ℝ) ≤ Moment.load β i j h := by
  obtain ⟨b,B,hb,hB,hs⟩ := Pressure.compact_interval hK hp
  obtain ⟨c,hc,ht⟩ := interval hN hij hik hjk hb hB
  exact ⟨c,hc,fun β hβ => ht β ⟨hs hβ.1,hβ.2⟩⟩

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Root
