module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Hilbert
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Generation

/-! The rectangle and compact algebras of the vacuum sector,
written in terms of the compressed physical observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open UniqueCFT.Entropy UniqueCFT.Entropy.Planar
open Ultra Recover
open Light.Plane (InRect At)

variable {U : Ultrafilter ℕ} {V : Ultrafilter Index} {t : ℕ → ℝ}
    (b : ℕ → Band) (hv : (V : Filter Index) ≤ mesh U) (ht : Tendsto t U atTop)

def operatorsOn (S : Light.Patch → Prop) : Operators (Hilbert b hv ht) :=
  {T | ∃ P X, S P ∧ Wave.On V P X ∧ observe b hv ht X = T}

theorem operatorsOn_eq (S : Light.Patch → Prop) :
    operatorsOn b hv ht S = readingsOn (realize b hv ht) S := by
  ext T
  simp only [operatorsOn,readingsOn,Set.mem_ofPred_eq,realize_observe]

theorem operatorsOn_star {S : Light.Patch → Prop} {T : Hilbert b hv ht →L[ℂ] Hilbert b hv ht}
    (h : T ∈ operatorsOn b hv ht S) : star T ∈ operatorsOn b hv ht S := by
  rw [operatorsOn_eq] at h ⊢
  exact readingsOn_star h

theorem localNet_eq :
    localNet b hv ht = algebra (fun D => operatorsOn b hv ht (InRect V t D)) := by
  simp only [operatorsOn_eq]
  rfl

theorem compactNet_eq :
    compactNet b hv ht = algebra (fun D => operatorsOn b hv ht (At V t D)) := by
  simp only [operatorsOn_eq]
  rfl

variable {D : Set ℂ} {P : Light.Patch} {X : operators Wave.Layer}

theorem observe_mem_compact (hp : At V t D P) (hx : Wave.On V P X) :
    observe b hv ht X ∈ compactNet b hv ht D := by
  rw [← realize_observe]
  exact mem_broadNet _ hp hx

theorem localNet_le {M : VonNeumannAlgebra (Hilbert b hv ht)} :
    localNet b hv ht D ≤ M ↔ ∀ P X, InRect V t D P → Wave.On V P X → observe b hv ht X ∈ M := by
  simp only [localNet,rectNet_le,realize_observe]

theorem compactNet_le {M : VonNeumannAlgebra (Hilbert b hv ht)} :
    compactNet b hv ht D ≤ M ↔ ∀ P X, At V t D P → Wave.On V P X → observe b hv ht X ∈ M := by
  simp only [compactNet,broadNet_le,realize_observe]

theorem localNet_mono : Monotone (localNet b hv ht) := rectNet_mono _ _

theorem compactNet_mono : Monotone (compactNet b hv ht) := broadNet_mono _ _

theorem localNet_le_compact (D : Set ℂ) : localNet b hv ht D ≤ compactNet b hv ht D :=
  rectNet_le_broadNet _ _ _

theorem generated_observe (h : Generation t (realize b hv ht)) (hd : IsOpen D)
    (hp : At V t D P) (hx : Wave.On V P X) : observe b hv ht X ∈ localNet b hv ht D := by
  rw [← realize_observe]
  exact h.mem hd hp hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
