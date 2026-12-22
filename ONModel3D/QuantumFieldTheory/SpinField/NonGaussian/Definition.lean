module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Definition
public import Mathlib.Data.EReal.Basic
public import Mathlib.Order.LiminfLimsup
public import Mathlib.Probability.Distributions.Gaussian.Basic

/-!
# The XY spin field at the free susceptibility threshold

The lattice normalization uses the full dot product. The same direction is
tested in all four slots of the Euclidean cumulant. The Wightman pairings
retain the original order inside each pair.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian

open Critical Filter MeasureTheory ProbabilityTheory
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open scoped InnerProductSpace Topology

/-- The dot-product two-point function of the planar spin. -/
def twoPoint (ν : ProbabilityMeasure (SpinConfiguration 2)) (x : Site) : ℝ :=
  ∫ σ, ⟪(σ 0).val, (σ x).val⟫_ℝ ∂ν.toMeasure

/-- The first inverse temperature at which the whole-lattice free
susceptibility diverges, as in infrared/scale.md. -/
def betaChi : ℝ :=
  sInf {β : ℝ | 0 ≤ β ∧ ∃ ν : ProbabilityMeasure (SpinConfiguration 2),
    IsFreeBoundaryState β ν ∧ ¬ Summable (twoPoint ν)}

/-- The sum X_n in the centered integer cube, including the origin. -/
def boxSum (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : ℕ) : ℝ :=
  ∑ x ∈ box n, twoPoint ν x

/-- The field of growth/README.md on the full range of fine spacings.
The factor already includes the lattice volume. -/
def IsNormalized (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : Spacing → SpinConfiguration 2 → Field 2) : Prop :=
  ∀ a, Measurable (F a) ∧ (a.val ≤ 1 → ∀ (σ : SpinConfiguration 2) (f : SpinTest 2),
    let n := ⌊a.val⁻¹⌋₊
    HasSum (fun x : Site => (Real.sqrt ((n : ℝ) ^ 3 * boxSum ν n))⁻¹ *
      ⟪f (fun i => a.val * (x i : ℝ)), (σ x).val⟫_ℝ) (F a σ f))

/-- The scalar evaluation at this vector test reads the component along e. -/
def directionalTest (e : SpinSpace 2) (f : RealTest) : SpinTest 2 :=
  SchwartzMap.postcompCLM ((ContinuousLinearMap.id ℝ ℝ).smulRight e) f

/-- A quartet of nonnegative real Schwartz functions, each nonzero.
Their supports may overlap and the tests may coincide. -/
def IsQuartet (f : Fin 4 → RealTest) : Prop :=
  ∀ i, f i ≠ 0 ∧ ∀ x, 0 ≤ f i x

/-- The three Wick pairings for a centered field. -/
def wickSum {K : Type*} [CommSemiring K] (C : Fin 4 → Fin 4 → K) : K :=
  C 0 1 * C 2 3 + C 0 2 * C 1 3 + C 0 3 * C 1 2

/-- Joint fourth cumulant for the centered projected observables. -/
def fourthCumulant (μ : FieldLaw 2) (e : SpinSpace 2) (f : Fin 4 → RealTest) : ℝ :=
  let X := fun (i : Fin 4) (ω : Field 2) => ω (directionalTest e (f i))
  (∫ ω, ∏ i, X i ω ∂μ.toMeasure) - wickSum (fun i j => ∫ ω, X i ω * X j ω ∂μ.toMeasure)

/-- Product of the four individual L² norms. -/
def normProduct (μ : FieldLaw 2) (e : SpinSpace 2) (f : Fin 4 → RealTest) : ℝ :=
  ∏ i, Real.sqrt (∫ ω : Field 2, (ω (directionalTest e (f i))) ^ 2 ∂μ.toMeasure)

/-- The negative fourth cumulant divided by the norm product, as in (1). -/
def deficit (μ : FieldLaw 2) (e : SpinSpace 2) (f : Fin 4 → RealTest) : ℝ :=
  -fourthCumulant μ e f / normProduct μ e f

/-- The same mesh works for all fixed choices of direction and tests.
The unrestricted upper limit is over positive spacings tending to zero. -/
def HasStrictDeficit (ν : ProbabilityMeasure (SpinConfiguration 2))
    (F : Spacing → SpinConfiguration 2 → Field 2) (a : ℕ → Spacing) (μ : FieldLaw 2) : Prop :=
  ∀ (e : SpinSpace 2), ‖e‖ = 1 → ∀ f : Fin 4 → RealTest, IsQuartet f →
    (∀ᶠ b in (atBot : Filter Spacing), 0 < normProduct (ν.map (F b)) e f) ∧
    fourthCumulant μ e f < 0 ∧ 0 < deficit μ e f ∧
    Tendsto (fun j => deficit (ν.map (F (a j))) e f) atTop (𝓝 (deficit μ e f)) ∧
    0 < limsup (fun b => (deficit (ν.map (F b)) e f : EReal)) atBot

/-- A real linear observation of the Euclidean field has a non-Gaussian law. -/
def HasNonGaussianMarginal (μ : FieldLaw 2) : Prop :=
  ∃ f : SpinTest 2, ¬ IsGaussian (μ.toMeasure.map (fun ω => ω f))

/-- In each spin component, a product of four Schwartz tests detects
failure of Wick factorization of the real-time distributions. -/
def HasNonzeroTruncatedFourPoint (W : JointDistribution 2 (Fin 2)) : Prop :=
  ∀ i : Fin 2, ∃ (f : Fin 4 → SchwartzMap (Point 2) ℂ) (F : Test 2 4)
    (P : Fin 4 → Fin 4 → Test 2 2),
    (∀ x, F x = ∏ j, f j (x j)) ∧
    (∀ j k x, P j k x = f j (x 0) * f k (x 1)) ∧
    W 4 (fun _ => i) F ≠ wickSum (fun j k => W 2 (fun _ => i) (P j k))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian
end
