module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Plan
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Difference
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Initial

/-! Insert each color into the other grid. Subtracting at the
common endpoint expresses the scalar difference as the translated
increments of one array, prior to all projections. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update

open MeasureTheory QFTInfra.Foundation StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation renaming translate → moveSpin
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root Stress.Fixed.Construction.Mesh.Root.Nets

variable (N : Nets) (W : Grid.Window) {ν : Grid.Law}

theorem single_eq (p : Part) (b : Bool) :
    (∀ σ, Integrable (fun ω => (N.overlay W ν p).single b ω σ) Nets.law.toMeasure) ∧
      Mesh.Root.mean Nets.law.toMeasure ((N.overlay W ν p).single b) = N.common W ν p b := by
  let P := Grid.Net.plan W ν (Grid.heights N.k N.D) N.k (N.length b) (N.depth b)
  let X := fun ξ => Grid.centered ν (Grid.root ν (N.depth b) p (P.data ξ))
  let F (ω : Sample) (i : Nets.Label) :=
    N.read W ν p ω i ((N.cut ω i).filter fun j => j.1 = b)
  obtain ⟨B,hB,hV⟩ := valid W ν (Grid.heights N.k N.D) (N.length b)
    (by linarith only [N.hk] : 1 ≤ (N.k:ℝ)) (N.depth_one b)
  have hi (σ) : Integrable (fun ξ => X ξ σ) P.law.toMeasure :=
    Mesh.Root.grid_integrable hV one_pos hB (N.depth_one b) p σ
  refine (N.palm_publicPlan b).mean_eq (X := X) (F := F) hi ?_
  filter_upwards with ω i hi
  obtain ⟨hm,hb⟩ := Finset.mem_filter.mp hi
  change N.read W ν p ω i ((N.cut ω i).filter fun j => j.1 = b) =
    Grid.centered ν (Grid.root ν (N.depth b) p (N.design W ν b (N.record b (ω,i))))
  rw [← hb]
  exact pure_read N W p ω i ((N.mem_labels _ _ _).mp hm)

theorem initial_eq (p : Part) (b : Bool) :
    (∀ σ, Integrable (fun ω => ((N.overlay W ν p).update b).initial ω σ) Nets.law.toMeasure) ∧
      Mesh.Root.mean Nets.law.toMeasure ((N.overlay W ν p).update b).initial = N.common W ν p (!b) := by
  rw [show ((N.overlay W ν p).update b).initial = (N.overlay W ν p).single (!b) from
    funext fun ω => (N.inactive W ν p ω).initial_eq b]
  exact single_eq N W p _

theorem insert_eq (p : Part) (b : Bool)
    {r : ℕ} (hr : N.reach ≤ r)
    (hf : ∀ u ∈ box r, ∀ σ, Integrable (fun ω => N.changes W ν p b ω u σ)
      (N.palmLaw b).toMeasure) :
    Mesh.Root.mean Nets.law.toMeasure (N.overlay W ν p).joint - N.common W ν p (!b) =
      shiftSum r (restore (N.palmLaw b).toMeasure (N.intensity b) (N.changes W ν p b)) := by
  have hi := initial_eq N W (ν := ν) p b
  have hu : ((N.overlay W ν p).update b).Regular Nets.law.toMeasure r :=
    ⟨N.ordered W ν p hr b,stationary N W p r b,
      fun u hv σ => N.integrable_law W (hf u hv σ),hi.1⟩
  rw [← N.values_eq_restore,← hu.telescope,Overlay.final_eq,hi.2]

theorem common_sub (p : Part) {r : ℕ} (hr : N.reach ≤ r)
    (hf : ∀ b, ∀ u ∈ box r, ∀ σ, Integrable (fun ω => N.changes W ν p b ω u σ)
      (N.palmLaw b).toMeasure) :
    N.common W ν p true - N.common W ν p false = shiftSum r (N.difference W ν p) := by
  have ht := insert_eq N W p true hr (hf true)
  have hs := insert_eq N W p false hr (hf false)
  rw [Nets.difference,shiftSum_sub,Nets.restored,Nets.restored, ← ht, ← hs]
  simp only [Bool.not_true,Bool.not_false]
  abel

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update
