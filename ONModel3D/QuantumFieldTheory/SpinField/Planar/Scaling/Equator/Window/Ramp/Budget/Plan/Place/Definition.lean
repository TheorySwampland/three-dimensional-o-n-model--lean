module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Place.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Lattice

/-! The uniform replacement bounds use precisely the tail tests that
belong to the two types of plan. In a finite volume all previous white
readings remain part of the conditioning record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve

open Filter Finset StatisticalMechanics MeasureTheory Scale Shell
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian (betaChi boxSum)

variable {ν : State} {α : ℝ} {J : ℕ}

def rawQuarter (a : Reserve α J) (_hν : IsFreeBoundaryState betaChi ν)
    (C : ℝ) (d : Rate) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {R i : ℕ} {c : Site} {D : Finset Site}
    (t : Grid ν R N) (g : Gap c R D),
    t.Matches a C i → 1/g.width ≤ N^t.β → N^(4*d.p) ≤ R → t.tail g d.C d.α →
      t.Quarter (t.U g D) (t.W g D) ν (boxSum ν R)
        (D ∪ g.P ∪ t.W g D) g.P (truth D) d

def finiteQuarter (a : Reserve α J) (ν : State) (A : ℝ) (d : Rate) (l : ℕ) : Prop :=
  ∀ᶠ N : ℝ in atTop, ∀ {n B i : ℕ} {M δ m : ℝ} (g : Problem n M δ m B)
    (t : Grid ν g.R N) (G : Gap g.y g.R ∅) (k : ℕ) (u : Fin n → ℝ),
    0 < B → Range d l M δ m → u ∈ cube (Fin n) → t.Matches a A i →
    1/G.width ≤ N^t.β → (M*m^3)^d.p ≤ N → N^(4*d.p) ≤ g.R →
      t.finiteTail g G k u d.C d.α →
        t.Quarter (t.U G g.J) (t.W G g.J) g.μ (boxSum ν B) g.W G.P (g.seen k u) d

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Reserve
end
