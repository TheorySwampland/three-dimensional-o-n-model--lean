module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Report
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Standard
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Posterior.Field.Bounded

/-! At any fixed lattice spacing the finite signal and every
velocity have deterministic bounds. These suffice for the local
Gaussian plan at arbitrary temperature. No uniform bound on the
whole microscopic readout is inferred from this estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Grid

variable (W : Grid.Window) (ν : Grid.Law) (H : Marks) {k : ℕ} {M : ℝ} (ℓ : ℝ)

theorem valid (hk : 1 ≤ (k : ℝ)) (hM : 1 ≤ M) :
    ∃ B : ℝ, 1 ≤ B ∧ (Net.plan W ν H k ℓ M).Valid ν M 1 B (Net.capacity k) (Net.reach ℓ M) := by
  let R := Net.reach ℓ M
  let L : ℝ := (box R).card * (W.price k * normalization ν ℓ)
  have hs (ω : Net.Public H) (u : Net.Index k M × Fin 2) (σ : Ω) :
      |(Net.table W ν H k ℓ M ω).signal u σ| ≤ L :=
    W.channel_bound ν _ hk ℓ _ (H.range ω.2.2 u.1).2 _ _ _ σ
  refine ⟨Real.exp (L^2),Real.one_le_exp (sq_nonneg _),Net.measurable_table _ _ _ _ _ _,
    ?_,⟨L,hs⟩,Net.channels hk hM⟩
  intro ω
  refine ⟨?_,fun _ => Signal.field_dependsOn _ _ _,?_,?_⟩
  · change (Net.table W ν H k ℓ M ω).pos (Net.origin k M) = 0
    simp only [Net.table,Net.origin,Net.relative,show embed 0 = 0 by ext; simp [embed],
      smul_zero,turn_zero]
  · intro μ _ u
    exact Posterior.controlled_bounded μ (Signal.continuous_field _ _ _).measurable (hs ω u)
  intro i d j
  exact Posterior.controlled_bounded ν (Signal.continuous_field _ _ _).measurable
    (fun σ => W.channel_bound ν R hk ℓ _ (H.range ω.2.2 (show Net.Index k M from i).val).2 _ _ _ σ)

theorem roots (hk : 1 ≤ (k : ℝ)) (hM : 1 ≤ M) (ω : Net.Public H) (p : Part) :
    Continuous (Grid.root ν M p ((Net.plan W ν H k ℓ M).data ω)) := by
  obtain ⟨B,hB,h⟩ := valid W ν H ℓ hk hM
  obtain ⟨_,hb⟩ := h.bounded
  exact continuous_root (h.regular ω) one_pos hB hM (hb ω)
    (fun _ => Signal.continuous_field _ _ _) p

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
