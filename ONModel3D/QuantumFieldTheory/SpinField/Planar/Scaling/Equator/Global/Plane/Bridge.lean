module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Limit
public import UniqueCFT.Entropy.MatrixContinuity

/-! # Entropy convergence for finitely many angle digits in the free cubes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge

open Filter MeasureTheory Set
open scoped Topology
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open UniqueCFT.Entropy
open NonGaussian (betaChi)
open CenterPlane
open Stiffness.Markov (level lower upper given mirror reindex)

variable {s t u : Finset Bit} {ν : ProbabilityMeasure (SpinConfiguration 2)}

/-- All matrix entries converge with the exterior completely read at every
volume. The block of digits may be different at each of the finitely many sites. -/
theorem state (hν : IsFreeBoundaryState betaChi ν) (s : Finset Bit) :
    Tendsto (fun n => localState (data (sample n)) s) atTop (𝓝 (localState (data ν) s)) :=
  tendsto_pi_nhds.mpr fun x => tendsto_pi_nhds.mpr fun y => entry_limit hν x y

theorem finite (hν : IsFreeBoundaryState betaChi ν) (s : Finset Bit) :
    Tendsto (fun n => regionEntropy (data (sample n)) s) atTop
      (𝓝 (regionEntropy (data ν) s)) :=
  tendsto_entropy (state hν s) (.of_forall fun _ => (localState_posSemidef ..).isHermitian)
    (localState_posSemidef ..).isHermitian

theorem entropy (hν : IsFreeBoundaryState betaChi ν) (A : Finset Sweep.Site) (k : ℕ) :
    Tendsto (fun n => regionEntropy (data (sample n)) (block k A)) atTop
      (𝓝 (regionEntropy (data ν) (block k A))) :=
  finite hν (block k A)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Plane.Bridge
end
