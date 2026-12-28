module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Definition.BondCurrent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition

/-!
# One insertion of the angular current at the susceptibility threshold

The current is smeared by an angle integrated along each oriented bond.
All spin slots may overlap, including with the support of the current test.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open scoped ContDiff Topology

/-- Integrate a real test along a bond of physical length a. -/
def bondAngle (a : Spacing) (i : Fin 3) (x : Site) (h : RealTest) : ℝ :=
  ∫ t in Set.Icc 0 a.val, h ((fun j => a.val * (x j : ℝ)) + Pi.single i t)

/-- One angular current against n magnetic tests. The current test has
compact support, so only a finite number of bonds contribute. -/
def latticePairing (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : LatticeFamily) (a : Spacing) (i : Fin 3) (h : RealTest)
    {n : ℕ} (f : Fin n → SpinTest 2) : ℝ :=
  ∑' x : Site, bondAngle a i x h *
    ∫ σ, bond betaChi i x σ * ∏ k, F a σ (f k) ∂ν.toMeasure

/-- The mixed kernel with one current at p and any finite magnetic word. -/
abbrev Insertion : Type :=
  (n : ℕ) → Fin 3 → (Fin n → SpinTest 2) → Point 2 → ℝ

/-- Locally in the magnetic positions, each mixed kernel is a signed
measure. The finite measures also carry one color label for each slot. -/
def HasLocalMeasures (K : Insertion) : Prop :=
  ∀ (n : ℕ) (i : Fin 3) (p : Point 2) (D : Set (Point 2)), IsCompact D →
    ∃ P Q : Measure (Config 2 n × (Fin n → Fin 2)), IsFiniteMeasure P ∧ IsFiniteMeasure Q ∧
      ∀ f : Fin n → SpinTest 2, (∀ k, tsupport ⇑(f k) ⊆ D) →
        let obs := fun z : Config 2 n × (Fin n → Fin 2) => ∏ k, f k (z.1 k) (z.2 k)
        K n i f p = (∫ z, obs z ∂P) - ∫ z, obs z ∂Q

/-- The same subsequence gives all orders, all three current directions
and all compactly supported smooth tests. -/
def IsInsertionLimit (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : LatticeFamily) (a : ℕ → Spacing) (K : Insertion) : Prop :=
  HasLocalMeasures K ∧
    ∀ (n : ℕ) (i : Fin 3) (f : Fin n → SpinTest 2), (∀ k, HasCompactSupport ⇑(f k)) →
      ContDiff ℝ ∞ (K n i f) ∧
      ∀ h : RealTest, HasCompactSupport ⇑h →
        Tendsto (fun j => latticePairing ν F (a j) i h f) atTop
          (𝓝 (∫ p, h p * K n i f p))

/-- The current smeared against the gradient of a scalar angle. -/
def gradientPairing (K : Insertion) (ξ : RealTest) {n : ℕ} (f : Fin n → SpinTest 2) : ℝ :=
  ∑ i : Fin 3, ∫ p, fderiv ℝ ξ p (Pi.single i 1) * K n i f p

/-- The induced test variation −ξ J f, with unit charge. -/
def variation (ξ : RealTest) (f : SpinTest 2) : SpinTest 2 :=
  -(SchwartzMap.smulLeftCLM (SpinSpace 2) ξ (SchwartzMap.postcompCLM generator f))

/-- Unit-charge Ward identity on every finite magnetic word. -/
def UnitWard (μ : FieldLaw 2) (K : Insertion) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ k, HasCompactSupport ⇑(f k)) →
    ∀ ξ : RealTest, HasCompactSupport ⇑ξ →
      gradientPairing K ξ f =
        ∑ k, mixedMoment μ (Function.update f k (variation ξ (f k)))

/-- The same-component two-point pairing in the centered magnetic limit. -/
def spinPair (μ : FieldLaw 2) (f g : RealTest) : ℝ :=
  ∫ φ, φ (componentTest 0 f) * φ (componentTest 0 g) ∂μ.toMeasure

/-- A nonzero, nonnegative compactly supported magnetic test. -/
def PositiveTest (f : RealTest) : Prop :=
  HasCompactSupport ⇑f ∧ f ≠ 0 ∧ ∀ x, 0 ≤ f x

/-- Every two positive windows have strictly positive covariance.
For separated windows an angle constant on each support makes a
strictly negative current pairing away from both magnetic supports. -/
def SeparatedResponse (μ : FieldLaw 2) (K : Insertion) : Prop :=
  ∀ f g : RealTest, PositiveTest f → PositiveTest g →
    0 < spinPair μ f g ∧
    (Disjoint (tsupport ⇑f) (tsupport ⇑g) →
      ∃ ξ : RealTest, HasCompactSupport ⇑ξ ∧
        tsupport ⇑f ⊆ interior {x | ξ x = 1} ∧ tsupport ⇑g ⊆ interior {x | ξ x = 0} ∧
        gradientPairing K ξ ![componentTest 0 f, componentTest 1 g] = -spinPair μ f g)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
