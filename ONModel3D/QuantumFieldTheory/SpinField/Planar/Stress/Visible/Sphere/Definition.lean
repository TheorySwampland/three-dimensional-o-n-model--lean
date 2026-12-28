module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Insertion.Radial.Path
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Band

/-! Magnetic words above a fixed positive plane. Their reflection norm
uses only the scalar kernel K. A single local probe is paired with
these words through its separated readings. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Insertion.Radial
open scoped Topology InnerProductSpace ContDiff

/-- Words whose points are on the far side of the plane at time ρ/2. -/
structure PlaneWord (ρ : ℝ) where
  length : ℕ
  label : Fin length → Fin 2
  point : Config 2 length
  distinct : Function.Injective point
  above : ∀ i, ρ / 2 < point i 0

def planeMirror (ρ : ℝ) (x : Point 2) : Point 2 :=
  (QFTInfra.CFT.reflection axisTime).mulVec x + ρ • axisTime

def planePair (K : Kernel 2) (ρ : ℝ) (a b : PlaneWord ρ) : ℝ :=
  K (a.length + b.length) (Fin.append a.label b.label)
    (Fin.append (planeMirror ρ ∘ a.point) b.point)

def planeNorm (K : Kernel 2) (ρ : ℝ) {ι : Type} [Fintype ι]
    (a : ι → PlaneWord ρ) (w : ι → ℝ) : ℝ :=
  Real.sqrt (∑ i, ∑ j, w i * w j * planePair K ρ (a i) (a j))

abbrev Reading := (m : ℕ) → (Fin m → Fin 2) → Config 2 m → ℝ

/-- The plane estimate for the k-th special conformal derivative.
Its constants are uniform over all finite linear combinations. -/
def PlaneBound (K : Kernel 2) (p : ℝ) (k : ℕ) (F : Reading) : Prop :=
  ∃ C R : ℝ, 0 < C ∧ 0 < R ∧ ∀ ρ : ℝ, 0 < ρ → ρ < R →
    ∀ {ι : Type} [Fintype ι] (a : ι → PlaneWord ρ) (w : ι → ℝ),
      |∑ i, w i * F (a i).length (a i).label (a i).point| ≤
        C * ρ ^ ((k : ℝ) - p) * planeNorm K ρ a w

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Sphere
end
