module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Class.Sweep

/-!
# Changing the spectator representative in a rotation measurement

The lattice sequence of observables fixes the reading. The chosen
support radii can differ between the reflected tower source and
its representative in the joint family.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open Construction
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {Y Y' : PointSource n} {Δ B : ℝ}

def Leg.transport (P : Leg ν z Δ Y) (he : Y.X = Y'.X) : Leg ν z Δ Y' where
  source := P.source
  degree := P.degree
  hidden := P.hidden
  color := P.color
  sites := P.sites
  center := P.center
  apart := P.apart
  moves := P.moves
  value := P.value
  limit := by
    refine P.limit.congr fun j => ?_
    unfold PointSource.reading
    congr 1
    funext i
    fin_cases i
    · rfl
    · rfl
    · exact congrFun he j

def Split.transport (P : Split ν z Δ Y) (he : Y.X = Y'.X) : Split ν z Δ Y' :=
  ⟨P.count,P.weight,fun i => (P.leg i).transport he⟩

theorem Contour.transport (Q : Contour n) (he : Y.X = Y'.X) (j : ℕ) (X : Observable) :
    Q.integral ν Y j X = Q.integral ν Y' j X := by
  rw [integral,integral,he]

def Sweep.transport (P : Sweep ν z Δ B Y) (he : Y.X = Y'.X) : Sweep ν z Δ B Y' where
  contour := P.contour
  test := P.test
  unit := P.unit
  stress := P.stress
  cubic := P.cubic
  agrees := P.agrees
  rigid := by
    filter_upwards [P.rigid] with t ht
    obtain ⟨Q,hq⟩ := ht
    exact ⟨Q.transport he,hq.congr fun j => P.contour.transport he j _⟩
  value := P.value
  limit := P.limit.congr fun j => P.contour.transport he j _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Class
end
