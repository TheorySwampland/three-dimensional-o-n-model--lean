module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Term.Sum

/-! The weighted phase sum commutes with every continuous linear test of the whole location table. This covers the shell integral without choosing point representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo

open Network
open Chart.Phase (along geometric)
open scoped _root_.Ring Classical

set_option maxHeartbeats 2500000
set_option maxRecDepth 4800
set_option synthInstance.maxSize 2048

variable {r : ℕ} {θ τ : ℝ} {P : Type} [MeasurableSpace P]

local notation "G₀" => Fin r → ℝ
local notation "V₀" => (Fin r → ℝ) →L[ℝ] Table.Map P

theorem tested_sum (ht : τ ∈ Set.Ioo (0:ℝ) 1) (hθ : τ < θ) (L : Layers P r)
    {M : (Fin r → ℝ) →L[ℝ] Fin r → ℝ} (hu : IsUnit (1+M))
    (he : ∀ i, recover θ i (charges θ (1+M)) = geometric (1+M) i)
    (ℓ : Table.Map P →L[ℝ] ℝ) :
    HasSum (fun n => Chart.Phase.folded (ℓ.comp (phaseEntry P r τ n L)) M n)
      (ℓ.comp (Term.evaluate τ θ L M)) := by
  have hs := (ContinuousLinearMap.apply ℝ (V₀) L).hasSum (Term.summable P r ht).hasSum
  have hb : HasSum (fun j => ℓ.comp (phaseEntry P r τ j L))
      (ℓ.comp (Term.base P r τ L)) :=
    (ContinuousLinearMap.compL ℝ (G₀) (Table.Map P) ℝ ℓ).hasSum hs
  exact (weighted_slices P r ht.1.le hθ).period_sum (ht.1.trans hθ) L
    (ContinuousLinearMap.id ℝ _) ℓ hu he hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Touch.Halo
end
