module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Net

/-! The true thermal grid, with the same posterior as on the
full lattice, can be fed the spins of any enclosing free volume.
The bound is uniform in that volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Grid.Net (variancePrice capacity)
open Response.Root (affine Bounded)

variable {k p : ℕ} {ℓ M : ℝ}

theorem scalar_lp (W : Grid.Window) (d : Length.Band) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hp : 1 ≤ p)
    {Λ : Finset Site} (hΛ : box (Grid.Net.reach ℓ M) ⊆ Λ) (c : Part) :
    let X := (Grid.Net.plan W (XY.freeState d) H k ℓ M).scalars
      (XY.freeState d) ℓ M ((k:ℝ)^3) c
    lpNorm X p (XY.freeLaw d Λ).toMeasure ≤ price W k p * ℓ⁻¹ ^ 3 * M ^ 24 := by
  let T := Grid.Net.table W (XY.freeState d) H k ℓ M
  let V := fun ω => affine (polarization c) (T ω)
  have hk' : 1 ≤ (k:ℝ) := by linarith only [hk]
  have hT : Grid.MeasurablePlan M T := Grid.Net.measurable_table _ _ _ _ _ _
  obtain ⟨_,_,hv⟩ := valid W (XY.freeState d) H ℓ hk' hM
  have hV (ω) : Bounded (T ω) M 4096 (V ω) := by
    intro n _ i hi b
    exact Chain.weight_bound n c hM (Response.Root.pos_bound (hv.regular ω).center hi) b
  have hb := average_bound (ν := XY.freeState d) (Grid.Net.law H)
    (Signal.rate_pos (variancePrice W k))
    (show 1 ≤ max 2 (variancePrice W k) from (by norm_num : (1:ℝ) ≤ 2).trans
      (le_max_left _ _)) hM (by norm_num : (0:ℝ) ≤ 4096) hp
    (Grid.Net.channels hk' hM) (by positivity : 0 ≤ (k:ℝ)^3) (by linarith : 0 < ℓ)
    hT hV (Response.Root.measurable_affine hT (polarization c))
    (fun ω u => Gaussian.controlled_channel W d _ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _)
    (fun ω i _ _ => Gaussian.controlled_channel W d _ hk hℓ (H.range ω.2.2 i).2 _ _ _ _)
    (fun ω u => controlled_channel W d hΛ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _)
  refine hb.2.trans_eq ?_
  unfold price
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume
end
