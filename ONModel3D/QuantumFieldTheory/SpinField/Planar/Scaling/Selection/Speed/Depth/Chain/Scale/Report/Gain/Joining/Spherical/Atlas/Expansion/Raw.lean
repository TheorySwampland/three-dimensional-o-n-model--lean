module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas.Expansion.Reading

/-! The unmarked mixed reader of all sine inputs equals
the corresponding field expectation, with every frequency fixed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas

open Network Network.Flow Letter.Period.Magnetic Letter.Period.Magnetic.Initial
open Slot (Local Mass point)
open QFTInfra.Foundation (Point)
open Packing (Points cube)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (unitBumpTest isUnitBumpAt_unitBumpTest IsUnitBumpAt)
open MeasureTheory Filter
open scoped Topology Classical

namespace Expansion
variable {κ : Type} {F : Frame κ} {u Δ : ℝ} {η : Wide}

open Column Finset Metric
open Critical.Interaction (Kernel)

variable {m : ℕ} (t : Column.Kit F u Δ η)
    (d : Fin m → Input Δ) {K : Kernel 2} {f : (Fin m → Mass F u) → ℝ}

open Reference.Observation (sine)

variable {μ : FieldLaw 2}

theorem raw (hd : ∀ i, (d i).test = t.bump) (e : Fin m → Freq)
    (he : ∀ i, (d i).frequency = (e i).val) (hf : Separate f)
    (hμ : FirstZero.RegularLaw μ) (hm : RepresentsCompactMoments μ K)
    (h : Atomic t d K f) :
    f (fun i => t.mode (d i).color (e i) Δ) =
      ∫ ω, ∏ i, sine (d i).frequency (ω (d i).physical) ∂μ.toMeasure := by
  refine transport d f _ (fun i => t.power (d i).color) hμ hm ?_ ?_
  · intro Y i
    simp only [he]
    have hdec : (fun a b : Fin m => Classical.propDecidable (a = b)) =
        (inferInstance : DecidableEq (Fin m)) := Subsingleton.elim _ _
    rw [hdec]
    exact t.sum (d i).color (e i) (hf Y i)
  intro k
  have hp := flatten_preserving k
  have hi := (hp.integrable_comp_emb (flatten k).measurableEmbedding).mpr (moment d hm k).1
  rw [← hp.integral_comp']
  exact rectangles (μ := fun i => (volume : Measure (Points (k i)))) hf _
    (fun i => t.source (d i).color) (fun i _ hℓ => entire t _ _ hℓ)
    hi (atomic_ae t d hd hf h k)

end Expansion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Atlas
end
