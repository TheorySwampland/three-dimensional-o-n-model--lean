module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay.Moment
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Density.Energy

/-! The full-lattice and local free references satisfy the same
conditions on the interior used for a trial. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay

open MeasureTheory StatisticalMechanics PhaseDiagram LayerBridge.Surface
open NonGaussian (betaChi)

variable {μ ν : ProbabilityMeasure (SpinConfiguration 2)} {D Λ : Finset Site}

/-- Everything required from the reference away from the wired
approximation. In particular, exterior spins need not be symmetric. -/
structure Reference (ν μ : ProbabilityMeasure (SpinConfiguration 2)) (D : Finset Site) : Prop where
  inside : InRegion betaChi D μ
  pair : ∀ F ⊆ D, PairBound μ ν F
  centered : ∀ F ⊆ D, ∀ a, Centered μ F a

theorem Reference.full (hν : IsFreeBoundaryState betaChi ν) (D : Finset Site) :
    Reference ν ν D :=
  ⟨inRegion_of_gibbs (free_isGibbs hν) _, fun F _ => PairBound.full hν F,
    fun F _ => Centered.full hν F⟩

theorem Reference.local_free (hν : IsFreeBoundaryState betaChi ν) (hd : neighborhood D ⊆ Λ) :
    Reference ν (XY.freeLaw betaChi Λ) D := by
  have hs := (subset_neighborhood D).trans hd
  exact ⟨Density.in_region XY.aligned hd,
    fun F hF => PairBound.local_free hν (hF.trans hs),
    fun F hF => Centered.local_free _ (hF.trans hs)⟩

theorem Reference.local_box (hν : IsFreeBoundaryState betaChi ν) (o : Site)
    {d : ℕ} (hd : 1 ≤ d) :
    Reference ν (XY.freeLaw betaChi (move o (box (128 * d)))) (move o (box d)) := by
  apply Reference.local_free hν
  exact (Prediction.surround o d).trans (Prediction.move_inside
    (by rw [Prediction.gap_self]; omega))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Relay
end
