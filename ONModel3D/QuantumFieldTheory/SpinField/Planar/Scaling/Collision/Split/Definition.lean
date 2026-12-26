module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Higher
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Length
public import NonzeroQFT.RegularityMoment

/-! A two-center collision is first tested with one probability density
at each center. Translations on a common lattice suffice for smoothing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision

open Critical Filter MeasureTheory QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint IsUnitBumpAt shiftProbe)
open scoped Topology

def repeated (μ : FieldLaw 2) (k : ℕ) (f g : RealTest) : ℝ :=
  (moment μ (List.replicate k f) (List.replicate k g)).re

/-- Repeated windows centered at two specified distinct points. -/
def RepeatLimit (μ : FieldLaw 2) (k : ℕ) (x y : Point 2) (b : ℝ) : Prop :=
  ∀ f g : ℕ → RealTest, Concentrates f x → Concentrates g y →
    Tendsto (fun j => repeated μ k (f j) (g j)) atTop (𝓝 b)

/-- Independent positions of the different positive and negative insertions. -/
def MixedLimit (μ : FieldLaw 2) (k : ℕ) (x y : Point 2) (b : ℝ) : Prop :=
  ∀ f g : Fin k → ℕ → RealTest, (∀ i, Concentrates (f i) x) →
    (∀ i, Concentrates (g i) y) →
    Tendsto (fun j => moment μ (List.ofFn fun i => f i j) (List.ofFn fun i => g i j))
      atTop (𝓝 (b : ℂ))

/-- The same numbers work at every displacement in complex covariance units. -/
def CollisionLaw (μ : FieldLaw 2) (Δ : ℝ) (b : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, ∀ x y : Point 2, x ≠ y → MixedLimit μ k x y (b k * powerKernel Δ x y ^ k)

namespace Split

def OnGrid (u : Point 2) : Prop := ∃ (a : Spacing) (w : Site), latticePoint a.val w = u

/-- A pointwise upper bound on a finite average of translates of f. -/
def Covers (r : ℝ) (f F : RealTest) : Prop :=
  ∃ (n : ℕ) (c : Fin n → ℝ) (w : Fin n → Point 2), (∀ i, 0 ≤ c i) ∧
    (∑ i, c i) = 1 ∧ (∀ i, OnGrid (w i) ∧ ‖w i‖ ≤ r) ∧
    ∀ y, (∑ i, c i * shiftProbe (w i) f y) ≤ F y

def Smoothing : Prop :=
  ∀ {p : RealTest} {x : Point 2} {r : ℝ}, 0 < r → IsUnitBumpAt p x r →
    ∃ u : RealTest, Window u ∧ ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ f : RealTest, IsUnitBumpAt f x δ → Covers (2*r) f (p + ε • u)

/-- Moving all k legs of one sign together has a uniform modulus near
any two separated centers. -/
def Translation (μ : FieldLaw 2) : Prop :=
  ∀ (k : ℕ) (x y : Point 2), x ≠ y → ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧
    ∀ (f g : RealTest), IsUnitBumpAt f x δ → IsUnitBumpAt g y δ →
    ∀ u, OnGrid u → ‖u‖ ≤ δ →
      |repeated μ k (shiftProbe u f) g - repeated μ k f g| ≤ C * ‖u‖

def Comparison (μ : FieldLaw 2) : Prop :=
  ∀ {r : ℝ} {f F g : RealTest}, Window f → Window F → Window g → Covers r f F →
    ∀ k : ℕ, ∃ u, OnGrid u ∧ ‖u‖ ≤ r ∧
      repeated μ k (shiftProbe u f) g ≤ repeated μ k F g

def Unique (μ : FieldLaw 2) : Prop :=
  ∀ (k : ℕ) (x y : Point 2), x ≠ y → ∃ b : ℝ, RepeatLimit μ k x y b

end Split
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision
end
