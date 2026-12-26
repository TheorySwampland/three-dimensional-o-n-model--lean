module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep.Estimate
public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Precise.Result

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep

open Filter MeasureTheory LeeYang PhaseDiagram Moderate Scan Precise
open scoped Topology

theorem bounds {N : ℕ+} {β : ℝ} {a b c : Fin N}
    (hβ : 0 < β) (hab : a ≠ b) (hca : c ≠ a) (hcb : c ≠ b) :
    ∀ᶠ u in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop, ∀ s h, Pressure.Window β a b k u s h →
      ∀ {R : ℕ} (P : Plan (DyadicTorus k) R), P.Valid → ∀ j v, u ^ 10 ≤ v → v ≤ 1 →
        intensity hab (dyadicAction β a b k s h) P j ≤ v →
        Bounds hab (dyadicAction β a b k s h) P j c (level β a b k s h) u v := by
  obtain ⟨C, hC, hI⟩ := Precise.exists_estimate hab hβ
  exact of_estimate_bound hβ hab hca hcb hC hI

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Sweep
end
