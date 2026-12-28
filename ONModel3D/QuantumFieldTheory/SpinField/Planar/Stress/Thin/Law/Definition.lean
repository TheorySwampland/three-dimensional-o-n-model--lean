module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Field.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin.Laplace.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Wick.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Component

/-!
# Scalar laws of the centered pin readings

A finite cutoff at physical radius q gives an actual tempered field.
Every fixed compact window lies inside this cutoff eventually.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law

open Critical Filter MeasureTheory QFTInfra.Foundation StatisticalMechanics
open scoped Topology

def point (q : ℕ) (x : Site) : Point 2 := fun i => (x i : ℝ) / q

def weight (q : ℕ) (f : RealTest) (x : Site) : ℝ :=
  (q : ℝ) ^ (-(5 / 2 : ℝ)) * f (point q x)

def reading (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ) (f : RealTest) :
    SpinConfiguration 2 → ℝ :=
  Laplace.read (H ν s) (box (q ^ 2)) (weight q f)

structure Limit (ν : ProbabilityMeasure (SpinConfiguration 2)) (s q : ℕ → ℕ) (μ : FieldLaw 1) :
    Prop where
  weak : ∀ f : RealTest, Tendsto (fun n => ν.map (reading ν (s n) (q n) f))
    atTop (𝓝 (μ.map (fun ω => ω (componentTest 0 f))))
  joint : ∀ (m : ℕ) (f : Fin m → RealTest),
    Tendsto (fun n => ν.map (fun σ i => reading ν (s n) (q n) (f i) σ))
      atTop (𝓝 (μ.map (fun ω i => ω (componentTest 0 (f i)))))
  pair : ∀ f g : RealTest, HasCompactSupport ⇑f → HasCompactSupport ⇑g →
    Tendsto (fun n => ∫ σ, reading ν (s n) (q n) f σ * reading ν (s n) (q n) g σ ∂ν.toMeasure)
      atTop (𝓝 (∫ ω, ω (componentTest 0 f) * ω (componentTest 0 g) ∂μ.toMeasure))
  moment : OrderedPhase.Wick.MomentData μ
  center : ∀ f : SpinTest 1, (∫ ω, ω f ∂μ.toMeasure) = 0

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.WallGate.Thin.Law
end
