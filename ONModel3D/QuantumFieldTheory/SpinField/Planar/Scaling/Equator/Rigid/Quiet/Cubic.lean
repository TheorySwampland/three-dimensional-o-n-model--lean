module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Vector
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Prediction

/-! Cubic symmetry identifies all three terminal wall predictions.
One prescribed spatial direction measures the whole divergence signal
at every late time. There is no time-dependent choice of component. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet

open Critical Collision Filter NonGaussian Stress.Fixed
open Stress (direction)
open Stress.Fixed.Construction
open Peak.Wall (terminal initial)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw vector signal local_vector bounded_vector)
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)

variable {U : Raw} {V : ℝ → Raw} {ν : State}

theorem equal_components (hu : CubicTensor U) (a : Spacing) (n : ℕ) (i j : Fin 3) :
    prediction (vector a U i) n = prediction (vector a U j) n := by
  let π := Equiv.swap i j
  let s := fun _ : Fin 3 => true
  have he : (fun σ => vector a U (π i) (σ ∘ signedPermutation π (direction ∘ s))) =
      vector a U i := by
    funext σ
    rw [vector,Pi.smul_apply,Construction.Mesh.Grid.divergence_cubic hu σ π s i]
    simp [vector,s,direction]
  have ht := prediction_signedPermutation (vector a U (π i)) n π s
  rw [he,show π i = j from Equiv.swap_apply_left i j] at ht
  exact ht

theorem total (t : ℝ) (hv : CubicTensor (V t)) (j : Fin 3) :
    signal V t = 3 * prediction (vector (spacing t) (V t) j) (terminal t) := by
  unfold signal
  exact (Finset.sum_congr rfl (fun i _ => equal_components hv (spacing t) (terminal t) i j)).trans
    (by simp)

variable (hν : IsFreeBoundaryState betaChi ν)
    (hV : ∀ ρ : ℝ, 0 < ρ → ∀ᶠ t in atTop, ∃ r B, Construction.Mesh.Local ν (V t) r B ∧
      r+1 ≤ initial ρ t ∧ ∀ i j, IsBoundedObservable (fun σ => V t σ i j))

def forceTemplate (j : Fin 3) : Peak.Wall.Template (signal V) where
  X t := vector (spacing t) (V t) j
  A := 3
  pos := by norm_num
  bounded := by
    filter_upwards [hV 1 one_pos] with t ht
    obtain ⟨_,_,_,_,hb⟩ := ht
    exact bounded_vector hb (spacing t) j
  localize ρ hρ := by
    filter_upwards [hV ρ hρ] with t ht
    obtain ⟨_,_,hu,hr,_⟩ := ht
    exact (Displacement.InBox.enlarge (local_vector hν hu (spacing t) j) hr).dependsOn
  read := by
    filter_upwards [hV 1 one_pos] with t ht
    obtain ⟨_,_,hu,_⟩ := ht
    exact (total t hu.cubic j).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Quiet
end
