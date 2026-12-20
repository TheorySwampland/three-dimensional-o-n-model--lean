module

public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Energy
public import ONModel3D.StatisticalMechanics.LayerBridge.Exterior.Plane

/-! With one unit period and no conditioning, the gradient sum on the
perpendicular central square is sublinear, os/vector/surface.md, line 120. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior

open Filter
open scoped Topology

open MeasureTheory PhaseDiagram XY.Current

variable {N : ℕ+} {β : ℝ} {B Ω : Finset Site}
    {μ ν : ProbabilityMeasure (SpinConfiguration N)} {Q : Spin N → ℝ} {C : ℝ}

open LayerChain Surface

theorem axis_estimate (hQ : Continuous Q) (he : ConditionalEnergy β hQ (fun L => L))
     (k : Fin 3) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L in atTop, ∀ μ : ProbabilityMeasure (SpinConfiguration N),
      IsGibbsState β μ → translate (Pi.single k 1) μ = μ →
        energy (face k L) (mean μ Q) ≤ ε * (L:ℝ) := by
  obtain ⟨a,ha,he⟩ := he
  filter_upwards [ha.eventually_lt_const hε,eventually_gt_atTop 0] with L hl hL μ hμ hx
  have hp : 0 < (L:ℝ) := Nat.cast_pos.mpr hL
  have h := (face_energy_le k L (mean μ Q) (mean_periodic hx hQ)).trans
    ((he L).1 μ (inRegion_of_gibbs hμ _))
  apply le_of_mul_le_mul_left _ hp
  exact h.trans (((div_lt_iff₀ (sq_pos_of_pos hp)).mp hl).le.trans_eq
    (by rw [sq,mul_left_comm]))

end QFTModel.ONModel3D.StatisticalMechanics.LayerBridge.Exterior
end
