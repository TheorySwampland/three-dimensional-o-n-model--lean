module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Edge.Digit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane.Clock
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Light.Plane.Discrete

/-! Genuine finite readings on each row with common bounds on
operator norm and physical support, followed by positive heat. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Equator.Loop.Time Equator.Loop.Time.Light
open Equator.Plane.Bridge (Config)
open Length (Band)
open scoped Topology InnerProductSpace

open Ultra UniqueCFT.Entropy
open Light.Plane (InBox count)

/-- Whole-plane operators cut out by genuine finite digit matrices,
with a common norm bound and a common physical box. -/
def FiniteReading (b : ℕ → Band) (t : ℕ → ℝ)
    (T : operators (family b)) : Prop :=
  ∃ R K : ℝ, 0 < R ∧ 0 < K ∧ ∀ i : ℕ, ∃ B : Finset Sweep.Site,
    InBox t R i B ∧ Edge.Fixed (b i) B K (T.val i)

/-- A finite sequence of genuine matrix insertions and strictly positive
heat gaps, ending at the observation plane. -/
inductive Discrete (b : ℕ → Band) (t : ℕ → ℝ) :
    sections (family b) → Prop where
  | vacuum : Discrete b t (Surface.Plane.vacuum b)
  | delay {ξ : sections (family b)} (hx : Discrete b t ξ) {s : ℝ} (hs : 0 < s) :
      Discrete b t (act (wholePower b (count t s)) ξ)
  | insert {ξ : sections (family b)} (hx : Discrete b t ξ) {s : ℝ} (hs : 0 < s)
      {T : operators (family b)} (hT : FiniteReading b t T) :
      Discrete b t (act (wholePower b (count t s)) (act T ξ))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Plane
end
