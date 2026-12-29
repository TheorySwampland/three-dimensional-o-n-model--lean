module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Measurable

/-! The moment price of the actual grid is uniform in the
temperature, the random height system and the lattice pitch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram QFTInfra.Foundation
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open scoped Topology

local notation "Ω" => SpinConfiguration 2

open Grid.Net (variancePrice capacity)
open Response.Root (affine Bounded)

variable {k p : ℕ} {ℓ M : ℝ}

def price (W : Grid.Window) (k p : ℕ) : ℝ :=
  3 * (k : ℝ)^3 * Grid.momentPrice (Signal.rate (variancePrice W k))
    (max 2 (variancePrice W k)) (capacity k) p

theorem price_pos (W : Grid.Window) (hk : 4 ≤ (k:ℝ)) (p : ℕ) : 0 < price W k p := by
  have hh := Grid.momentPrice_pos (Signal.rate_pos (variancePrice W k))
    (show 1 ≤ max 2 (variancePrice W k) from (by norm_num : (1:ℝ) ≤ 2).trans
      (le_max_left _ _)) (Grid.Net.capacity_pos k) p
  unfold price
  positivity

theorem scalar_lp (W : Grid.Window) (d : Length.Band) (H : Grid.Marks)
    (hk : 4 ≤ (k:ℝ)) (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hp : 1 ≤ p) (c : Part) :
    let X := (Grid.Net.plan W (XY.freeState d) H k ℓ M).scalars
      (XY.freeState d) ℓ M ((k:ℝ)^3) c
    lpNorm X p (XY.freeState d).toMeasure ≤ price W k p * ℓ⁻¹ ^ 3 * M ^ 24 := by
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
    (fun ω u => controlled_channel W d _ hk hℓ (H.range ω.2.2 u.1).2 _ _ _ _)
    (fun ω i _ _ => controlled_channel W d _ hk hℓ (H.range ω.2.2 i).2 _ _ _ _)
  refine hb.2.trans_eq ?_
  unfold price
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
end
