module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Probe
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice.Sum
import Mathlib.Tactic.Ring

/-! Negative-time spin readings are stable under taking differences.
Their measured action on the positive probes is linear. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology InnerProductSpace ComplexConjugate

local notation "Ω" => SpinConfiguration 2

def negative (X : Ω → ℝ) : Prop :=
  Continuous X ∧ ∃ T : Finset Site, (∀ x ∈ T, x 0 < 0) ∧ DependsOn X (T : Set Site)

def square (b : Length.Band) (X : Ω → ℝ) : ℝ :=
  ∫ σ, X σ * X (σ ∘ axisReflection 0 0) ∂(XY.freeState b).toMeasure

def measured (b : ℕ → Length.Band) (a z : ℕ → Spacing) (X : ℕ → Ω → ℝ)
    (f : Probe → ℂ) : Prop :=
  ∀ p, Tendsto (fun n => ((∫ σ, X n σ * value (a n) (z n) p σ
    ∂(XY.freeState (b n)).toMeasure : ℝ) : ℂ)) atTop (𝓝 (f p))

variable {b : ℕ → Length.Band} {a z : ℕ → Spacing} {X Y : ℕ → Ω → ℝ}
    {f g : Probe → ℂ}

theorem negative.sub {X Y : Ω → ℝ} (hx : negative X) (hy : negative Y) :
    negative (X-Y) := by
  obtain ⟨h₁,S,hS,hs⟩ := hx
  obtain ⟨h₂,T,hT,ht⟩ := hy
  refine ⟨h₁.sub h₂,S ∪ T,fun x h => (Finset.mem_union.mp h).elim (hS x) (hT x),?_⟩
  intro σ τ he
  exact congrArg₂ (·-·) (hs fun x hx => he _ (Finset.mem_union_left T hx))
    (ht fun x hx => he _ (Finset.mem_union_right S hx))

theorem measured.sub (hx : measured b a z X f) (hy : measured b a z Y g)
    (hX : ∀ᶠ n in atTop, negative (X n)) (hY : ∀ᶠ n in atTop, negative (Y n)) :
    measured b a z (fun n => X n - Y n) (fun p => f p - g p) := by
  intro p
  refine ((hx p).sub (hy p)).congr' ?_
  filter_upwards [hX,hY] with n hn hn'
  have ht := continuous_value (a n) (z n) p
  have hi : Integrable (fun σ => X n σ * value (a n) (z n) p σ) (XY.freeState (b n)).toMeasure :=
    (hn.1.mul ht).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hj : Integrable (fun σ => Y n σ * value (a n) (z n) p σ) (XY.freeState (b n)).toMeasure :=
    (hn'.1.mul ht).integrable_of_hasCompactSupport (.of_compactSpace _)
  simp only [Pi.sub_apply,sub_mul,integral_sub hi hj,Complex.ofReal_sub]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Plate.Lattice
end
