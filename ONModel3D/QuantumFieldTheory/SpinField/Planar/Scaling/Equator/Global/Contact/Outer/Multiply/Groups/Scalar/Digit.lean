module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Contact.Outer.Multiply.Groups.Scalar.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Collar.Lattice.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Bridge.Table

/-! Conditional scalar projections can pass from the full physical observation
to a transported digit record supported on the same sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply

open Critical Filter MeasureTheory
open Plane (Bit place)
open Plane.Bridge (Config)
open Plane.Bridge.Bits (table)
open Recovery.Plane (Realization Transports)
open Recovery.Plane.Contact (sampledInformation planePosition)
open Recovery.Cell (information_eq information_le)

theorem digit_le_sampled (a : Spacing) {K : Finset Bit} {Z : Set ℂ}
    (hK : ∀ i ∈ K, planePosition a i.1 ∈ Z) : table K ≤ sampledInformation a Z := by
  unfold sampledInformation
  rw [information_eq]
  intro A hA
  refine ⟨hA.1,fun x y hxy => hA.2 x y fun i hi => ?_⟩
  rw [Plane.word,Plane.word,hxy (place i.1) ⟨i.1,hK i hi,rfl⟩]

/-- A smaller transported digit table inherits magnetic scalar convergence
from the original spatial observation by the tower property. -/
theorem Scalar.project_digit {Ξ ι : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {μ : FieldLaw 2} {ν : ProbabilityMeasure Config} {π : ℕ → Ξ → Config} {g : Ξ → Field 2}
    {j : ι → ℕ} {V : Ultrafilter ι} {f : ι → Config → ℝ} {F : ℕ → Config → Field 2}
    (r : Realization ρ ν.toMeasure μ π g F) {a : ℕ → Spacing} {Z : Set ℂ} {K : ℕ → Finset Bit}
    (hK : ∀ n i, i ∈ K n → planePosition (a n) i.1 ∈ Z)
    {J : MeasurableSpace (Field 2)} (hD : Transports ρ ν.toMeasure μ π g (fun n => table (K n)) J)
    (hj : Tendsto j V atTop)
    (hf : Scalar ρ μ π g j V (fun p => ν.toMeasure[f p | sampledInformation (a (j p)) Z]))
    (hfM : ∀ p, MemLp (f p) 2 ν.toMeasure) :
    Scalar ρ μ π g j V (fun p => ν.toMeasure[f p | table (K (j p))]) :=
  Scalar.project_of_le r (fun _ => information_le _) hD
    (fun n => digit_le_sampled (a n) (hK n)) hj hf hfM

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Contact.Outer.Multiply
end
