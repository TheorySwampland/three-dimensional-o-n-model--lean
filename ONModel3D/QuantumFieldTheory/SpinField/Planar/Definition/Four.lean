module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Definition
public import ONModel3D.QuantumFieldTheory.SpinField.Definition.Conformal

/-!
# A four-spin criterion for the free XY field

The two-point coefficient is one for each real component. Only the
two-point distribution and the separated four-point function are input.
The spin-two test uses the shear with off-diagonal entries 1/√2.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open scoped Topology

/-- The real two-point distribution has no contact term. -/
def UnitCovariance (μ : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ i j : Fin 2, ∀ f g : RealTest,
    let C := fun x : Point 2 × Point 2 =>
      if i = j then radius (x.1 - x.2) ^ (-2 * Δ) * f x.1 * g x.2 else 0
    let pair := fun ω : Field 2 => ω (componentTest i f) * ω (componentTest j g)
    Integrable C ∧ Integrable pair μ.toMeasure ∧
      (∫ ω, pair ω ∂μ.toMeasure) = ∫ x, C x

/-- Four point positions with four independently chosen real spin labels. -/
abbrev Four : Type := (Fin 4 → Fin 2) → Config 2 4 → ℝ

/-- The continuous representative of the fourth moment at distinct positions. -/
def ReadsFour (μ : FieldLaw 2) (P : Four) : Prop :=
  ∀ l : Fin 4 → Fin 2, ContinuousOn (P l) {x | Function.Injective x} ∧
    ∀ f : Fin 4 → RealTest, (∀ i, HasCompactSupport ⇑(f i)) →
      (Pairwise fun i j => Disjoint (tsupport ⇑(f i)) (tsupport ⇑(f j))) →
      let moment := fun ω : Field 2 => ∏ i, ω (componentTest (l i) (f i))
      let density := fun x : Config 2 4 => P l x * ∏ i, f i (x i)
      Integrable moment μ.toMeasure ∧ Integrable density ∧
        (∫ ω, moment ω ∂μ.toMeasure) = ∫ x, density x

/-- Similarities and inversion at order four only. -/
def ConformalFour (P : Four) (Δ : ℝ) : Prop :=
  ∀ (l : Fin 4 → Fin 2) (x : Config 2 4), Function.Injective x →
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      P l (fun i => r • Q.mulVec (x i) + b) = r ^ (-4 * Δ) * P l x) ∧
    ((∀ i, x i ≠ 0) → P l (fun i => (radius (x i) ^ 2)⁻¹ • x i) =
      (∏ i, radius (x i) ^ (2 * Δ)) * P l x)

/-- The two possible orientations of a face diagonal. -/
def direction (s : Bool) : ℤ := if s then 1 else -1

/-- One of the two face diagonals in the first coordinate plane. -/
def unitDiagonal (s : Bool) : Point 2 :=
  (Real.sqrt 2)⁻¹ • ![1, (direction s : ℝ), 0]

/-- The radial reflection square of the normalized shear template. Invert
the first pair of sites at radius h, with weight h⁻²Δ for each spin.
Both dot products sum over the two real components. -/
def shearSquare (P : Four) (Δ h : ℝ) : ℝ :=
  ((2 * h) ^ (2 * Δ - 3) / 2 * h ^ (-2 * Δ)) ^ 2 *
    ∑ s : Bool, ∑ t : Bool,
      let x := h⁻¹ • unitDiagonal s
      let y := h • unitDiagonal t
      ((direction s : ℝ) * (direction t : ℝ) / 2) *
        ∑ i : Fin 2, ∑ j : Fin 2, P ![i, i, j, j] ![x, -x, y, -y]

/-- Equality in law of any given finite lists of magnetic observations. -/
def SameLaw (μ : FieldLaw 2) {n : ℕ} (f g : Fin n → SpinTest 2) : Prop :=
  μ.toMeasure.map (fun ω i => ω (f i)) = μ.toMeasure.map (fun ω i => ω (g i))

/-- The scalar field law under similarities and inversion. Tests for
inversion stay away from its pole. All components transform together. -/
def ConformalLaw (μ : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) →
    (∀ (Q : Matrix (Fin 3) (Fin 3) ℝ) (b : Point 2) (r : ℝ), Q.transpose * Q = 1 → 0 < r →
      ∃ g : Fin n → SpinTest 2, SameLaw μ f g ∧ ∀ i x,
        g i (r • Q.mulVec x + b) = r ^ (Δ - 3) • f i x) ∧
    ((∀ i, 0 ∉ tsupport ⇑(f i)) →
      ∃ g : Fin n → SpinTest 2, SameLaw μ f g ∧ ∀ i, g i 0 = 0 ∧
        ∀ x : Point 2, x ≠ 0 → g i x =
          radius x ^ (2 * Δ - 6) • f i ((radius x ^ 2)⁻¹ • x))

/-- Separated kernels at every order refer to the same law, including the
given fourth moment. The tests in the integral may overlap arbitrarily. -/
def AllOrders (μ : FieldLaw 2) (P : Four) (Δ : ℝ) : Prop :=
  ConformalLaw μ Δ ∧ Scales μ Δ ∧ OrthogonalLaw μ ∧
  ∃ (M : MomentFamily 2) (K : Kernel 2), RepresentsMoments μ M ∧
    RepresentsSeparated M K ∧ Conformal K Δ ∧ UnitTwoPoint K Δ ∧
    (∀ l x, Function.Injective x → K 4 l x = P l x) ∧
    ∀ (n : ℕ) (l : Fin n → Fin 2) (f : Fin n → RealTest),
      (∀ i, HasCompactSupport ⇑(f i)) →
      let density := fun x : Config 2 n => K n l x * ∏ i, f i (x i)
      Integrable density ∧
        mixedMoment μ (fun i => componentTest (l i) (f i)) = ∫ x, density x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress
end

noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current

open Critical.Interaction Filter QFTInfra.Foundation
open scoped Topology

/-- Radial reflection square of the antisymmetric pair at rn and −rn.
The two real components of P have unit two-point coefficient. Each pair
has an antisymmetrization factor of one half. Each reflected leg has
weight r⁻²Δ. Only 0 < r < 1 and unit vectors n enter the test. -/
def spinOneSquare (P : Stress.Four) (Δ : ℝ) (n : Point 2) (r : ℝ) : ℝ :=
  let x := r⁻¹ • n
  let y := r • n
  let a : Config 2 4 := ![x, -x, y, -y]
  ((2 * r) ^ (2 * Δ - 2) / 2 * r ^ (-2 * Δ)) ^ 2 *
    (P ![0, 1, 0, 1] a - P ![0, 1, 1, 0] a -
      P ![1, 0, 0, 1] a + P ![1, 0, 1, 0] a)

/-- One coefficient for the internal current in all spatial directions,
read entirely from the separated fourth moment. -/
def HasSpinOne (P : Stress.Four) (Δ J : ℝ) : Prop :=
  ∀ n : Point 2, radius n = 1 → Tendsto (spinOneSquare P Δ n) (𝓝[>] 0) (𝓝 J)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current
end
