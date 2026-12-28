module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Distance.Sample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Joint.Sequence.Record

/-! # Uniform conditional prediction on an individual region

The remote target may vary with the mesh and depend on every spin
in the second observation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint

open Critical Scaling MeasureTheory Filter
open Cell (information read mean)
open Strong.Mesh (field)
open Distance (sample)
open QFTInfra.Foundation
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2}

theorem trial {A B : ℕ → Set Site} {b : ℕ → Cut}
    (hS : IsRawField S) (ho : Distance.One A B ν S z a b)
    (η : ℝ) (he : 0 < η) :
    ∀ᶠ j in atTop, ∀ᶠ n in atTop, ∀ g : Ω → ℝ, Measurable[information (B n)] g →
      (∀ σ, g σ ∈ Set.Icc (0:ℝ) 1) →
      (∫ σ, ((ν.toMeasure[g | information (A n)]) σ -
        (ν.toMeasure[g | MeasurableSpace.comap (sample S z a b j n) inferInstance]) σ)^2
        ∂ν.toMeasure) < η^2 := by
  filter_upwards [ho (η^2) (pow_pos he _)] with j hj
  filter_upwards [hj] with n hn g hg hG
  have hm := hg.mono (Cell.information_le _) le_rfl
  have hd : DependsOn g (B n) := by
    rw [Cell.information_eq] at hg
    exact StatisticalMechanics.CenterPlane.dependsOn_of_observed hg
  refine lt_of_eq_of_lt ?_ (hn g hm hG hd)
  have hF : Measurable (field S z (a n)) := (lattice_scaled hS z (a n)).1
  refine integral_congr_ae ?_
  filter_upwards [mean_ae ν b j hF hm hG] with σ hσ
  exact congrArg (fun t => ((ν.toMeasure[g | information (A n)]) σ - t)^2) hσ.symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Joint
end
