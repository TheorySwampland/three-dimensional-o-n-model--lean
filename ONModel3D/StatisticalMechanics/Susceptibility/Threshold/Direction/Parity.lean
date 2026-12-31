module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction.Sign
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Determinant.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Odd.Reading
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Displacement.Report.Symmetry

/-! Both signs survive the interior Gibbs update. The spatial test
has no internal invariance requirement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction

open MeasureTheory PhaseDiagram Synchronous QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction.Displacement.Odd (Parity Test)
open Planar.Scaling.Thermal.Detect (gibbsAverage gibbsAverage_finite)
open Planar.Scaling.Thermal.Detect.Displacement.Report (wall_odd)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {X : Reading} {r : ℕ} {b : Bool} {d : Fin 3}

/-- Only spatial oddness is encoded here. -/
def reflection (d : Fin 3) : Parity := {Parity.axial d with internal := ∅}

theorem reflection_point (d : Fin 3) : (reflection d).point = axisReflection d 0 :=
  Parity.axial_point d

theorem Signed.test (hs : Signed true d X) (hx : DependsOn X (box r : Set Site)) :
    Test r X (reflection d) :=
  ⟨.of_continuous X.continuous,hx,fun _ h => (Set.notMem_empty _ h).elim,
    by rw [reflection_point]; exact hs.space rfl⟩

theorem Signed.predict (hs : Signed b d X) (hx : DependsOn X (box r : Set Site))
    (β : ℝ) (n : ℕ) : Signed b d (Determinant.predict β (box (n-1)) X) := by
  constructor
  · intro σ τ he
    let O : SpinSpace 2 ≃ₗᵢ[ℝ] SpinSpace 2 := LinearIsometryEquiv.neg ℝ
    have hτ : τ = rotateConfig O σ := funext fun x => Subtype.ext (he x)
    let Λ := box (n-1)
    change gibbsAverage β Λ X τ = -gibbsAverage β Λ X σ
    rw [hτ,gibbsAverage_finite X.continuous.measurable,gibbsAverage_finite X.continuous.measurable]
    change finiteExpectation β Λ (O ∘ (fun x => (σ x).val))
      (fun η => X (fillRegion _ (rotateConfig O σ) η)) = _
    have hneg (ω) := hs.spin ω (rotateConfig O ω) (fun _ => rfl)
    rw [rotate_expectation]
    simp only [rotate_fill,hneg,finiteExpectation,neg_mul,integral_neg,neg_div]
  · rintro rfl σ
    rw [← reflection_point]
    exact wall_odd (β := β) (hs.test hx) n σ

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Direction
end
