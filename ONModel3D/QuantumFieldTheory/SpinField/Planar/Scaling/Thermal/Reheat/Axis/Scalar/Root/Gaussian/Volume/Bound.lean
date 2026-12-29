module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Net
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Volume.Cubic

/-! A free box containing an actual Gaussian grid has the same
moment bound as the full state for the corresponding tensor entry. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design

open Critical MeasureTheory StatisticalMechanics.PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh

theorem volume_root_lp (d : Design) (b : Length.Band) {p n : ℕ} {ℓ M : ℝ}
    (hℓ : 4 ≤ ℓ) (hM : 1 ≤ M) (hp : 1 ≤ p) (hn : Grid.Net.reach ℓ M ≤ n)
    (i t : Fin 3) :
    lpNorm (d.root b ℓ M i t) p (XY.freeLaw b (box n)).toMeasure ≤
      d.cost p * ℓ⁻¹ ^ 3 * M ^ 24 := by
  let W := Grid.Window.standard d.k d.hk
  let H := Grid.heights d.k d.height
  let P := Grid.Net.plan W (XY.freeState b) H d.k ℓ M
  let X := P.scalars (XY.freeState b) ℓ M ((d.k:ℝ)^3)
  have hk : 1 ≤ (d.k:ℝ) := by linarith only [d.hk]
  obtain ⟨B,hB,h⟩ := valid W (XY.freeState b) H ℓ hk hM
  have hn' := Cut.box_subset hn
  have hc (c : Part) : Continuous (X c) ∧ DependsOn (X c) (box n : Set Site) := by
    obtain ⟨hc,hc'⟩ := plan_entry h one_pos hB hM
      (by positivity : 0 < (d.k:ℝ)^3) (by linarith : 0 < ℓ)
      (roots W (XY.freeState b) H ℓ hk hM) c
    exact ⟨hc,hc'.mono (Finset.coe_subset.mpr hn')⟩
  refine (Volume.tensor_lp b hp hc (Volume.scalar_lp W b H d.hk hℓ hM hp hn') i t).trans_eq ?_
  unfold cost W
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Design
