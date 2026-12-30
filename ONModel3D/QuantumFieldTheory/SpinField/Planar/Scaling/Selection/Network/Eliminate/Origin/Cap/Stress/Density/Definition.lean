module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Beyond

/-! Motion tested on exterior tables whose factors have disjoint supports. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction

open Critical Filter MeasureTheory NonGaussian
open Stress.Fixed (prediction)
open Stress.Multiple.Expansion.Window (Table)
open Equator.Rigid (axialUnit)
open Equator.Law (dimension)
open QFTInfra.Foundation
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

/-- Each monomial is supported away from its own diagonals. -/
def Separate {ι : Type} (A : Table ι) : Prop :=
  ∀ j k l, k ≠ l → Disjoint (tsupport ⇑((A.term j).f k)) (tsupport ⇑((A.term j).f l))

/-- Only separated off-plane tables need to move around the wall. -/
def Travels (hν : IsFreeBoundaryState betaChi ν) (S : LatticeFamily) (p : RealTest)
    (Q : FieldLaw 2) (R : Spacing) (L M ρ : ℝ) : Prop :=
  ∀ r : ℕ → ℕ, Tendsto r atTop atTop →
    Tendsto (fun i => law ν S (probeUnit ν S p) (sampleMesh R (r i))) atTop (𝓝 Q) →
    ∀ (X : ∀ i, Wall.Test (r i)) (P : ℝ), 0 ≤ P →
      (∀ᶠ i in atTop, prediction (X i).val (r i) ≤ P) →
      ∀ {ι : Type} [Fintype ι] (A : Table ι), A.compact → Separate A →
        (∀ j k x, x ∈ tsupport ⇑((A.term j).f k) → ρ*R.val < radius x ∧ x 0 ≠ 0) →
        Moves ν S (axialUnit hν) (sampleMesh R ∘ r) r (fun i => (X i).val) A
          (dimension p Q) R.val ρ L M

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Cap.Traction
end
