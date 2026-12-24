module

public import ONModel3D.StatisticalMechanics.Stiffness.Statement
public import ONModel3D.StatisticalMechanics.Stiffness.Frozen.Environment
public import ONModel3D.StatisticalMechanics.Stiffness.Mark.Chart
public import ONModel3D.StatisticalMechanics.Directional.Neighbor

/-! The two-colour environment of an ordered phase in infinite volume,
continuity/scalar-variance/transport.md, adjoint.md and potential.md for any
number of components.

The colours are two orthogonal unit axes E.p and E.q. The environment of a
configuration is the configuration with both coordinates replaced by their
absolute values, and all other components kept. A function of the environment
is a function of configurations, read at the covered configuration.

The objects of one colour depend only on the array a of the absolute
coordinates on its axis. They are defined for every homogeneous field s ≥ 0.
The signs have positive exterior signs, and the marked kernel is the supremum
over the finite boxes, which increase with the box. No path is lost at zero
field, since the box kernels increase to the kernel for every environment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color

open Filter MeasureTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit.FiniteSpin (sign)
open Directional (adjacent)
open Mark (Axes)
open scoped InnerProductSpace Topology ENNReal

variable {N : ℕ+}

section Colour

/-- The mean sign at frozen amplitudes, with positive exterior signs. -/
def magnet (β s : ℝ) (a : Site → ℝ) (x : Site) : ℝ :=
  ∫ ω, sign (ω x) ∂(Frozen.law β s a).toMeasure

/-- The two-point function of the signs at frozen amplitudes. -/
def correlation (β s : ℝ) (a : Site → ℝ) (x y : Site) : ℝ :=
  ∫ ω, sign (ω x) * sign (ω y) ∂(Frozen.law β s a).toMeasure

/-- The truncated two-point function of the signs at frozen amplitudes. -/
def covariance (β s : ℝ) (a : Site → ℝ) (x y : Site) : ℝ :=
  correlation β s a x y - magnet β s a x * magnet β s a y

/-- The conditional mean of the coordinate, the product of amplitude and mean sign. -/
def height (β s : ℝ) (a : Site → ℝ) (x : Site) : ℝ := a x * magnet β s a x

/-- The nearest-neighbour coupling. -/
def coupling (β : ℝ) (x y : Site) : ℝ := if y ∈ adjacent x then β else 0

/-- The field in a box from the homogeneous field and from the exterior coordinates. -/
def exteriorField (β s : ℝ) (Λ : Finset Site) (ξ : Site → ℝ) (x : Site) : ℝ :=
  s + ∑ y ∈ adjacent x \ Λ, β * ξ y

/-- The marked kernel of a box at real coordinates ξ. For the absolute
coordinates this is the box with positive exterior signs. -/
def boxKernel (β s : ℝ) (Λ : Finset Site) (ξ : Site → ℝ) (x y : Site) : ℝ :=
  if h : x ∈ Λ ∧ y ∈ Λ then
    Mark.kernel (fun i j : ↥Λ => coupling β i.val j.val) (fun i => exteriorField β s Λ ξ i.val)
      (fun i => ξ i.val) ⟨x, h.1⟩ ⟨y, h.2⟩
  else 0

/-- The marked kernel of the infinite volume, the total weight of the finite
completed paths. -/
def kernel (β s : ℝ) (a : Site → ℝ) (x y : Site) : ℝ := ⨆ Λ, boxKernel β s Λ a x y

/-- The marked mean of a source d on Q. -/
def marked (β s : ℝ) (a : Site → ℝ) (Q : Finset Site) (d : Site → ℝ) (x : Site) : ℝ :=
  (∑ y ∈ Q, kernel β s a x y * d y) / a x

/-- The marked potential of a source g on Q at the scale R, after the
conditional covariance of the signs has been subtracted. -/
def potential (β s : ℝ) (a : Site → ℝ) (R : ℝ) (Q : Finset Site) (g : Site → ℝ) (x : Site) : ℝ :=
  (∑ y ∈ Q, (kernel β s a x y - a x * a y * covariance β s a x y) * g y) /
    (R ^ 2 * height β s a x)

/-- The derivative of the logarithm of the partition function in the amplitude at x. -/
def force (β s : ℝ) (a : Site → ℝ) (x : Site) : ℝ :=
  s * magnet β s a x + β * ∑ y ∈ adjacent x, a y * correlation β s a x y

/-- The derivative of the mean sign at y in the amplitude at x. -/
def response (β s : ℝ) (a : Site → ℝ) (x y : Site) : ℝ :=
  (∫ ω, sign (ω y) * (sign (ω x) * (s + β * ∑ z ∈ adjacent x, a z * sign (ω z)))
    ∂(Frozen.law β s a).toMeasure) - magnet β s a y * force β s a x

/-- The derivative of the sum of g y * height y in the amplitude at x. -/
def pull (β s : ℝ) (a : Site → ℝ) (Q : Finset Site) (g : Site → ℝ) (x : Site) : ℝ :=
  (if x ∈ Q then g x * magnet β s a x else 0) + ∑ y ∈ Q, g y * a y * response β s a x y

end Colour

section Environment

/-- The absolute coordinates of a configuration along a vector. -/
def amplitude (v : SpinSpace N) (σ : SpinConfiguration N) (x : Site) : ℝ := |⟪v, (σ x).val⟫_ℝ|

/-- Forget the signs of both colours. -/
def cover (E : Axes N) (σ : SpinConfiguration N) : SpinConfiguration N := fun x => E.fold (σ x)

/-- The configurations with nonnegative coordinates on both axes. -/
def covered (E : Axes N) : Set (SpinConfiguration N) :=
  {η | ∀ x, 0 ≤ ⟪E.p, (η x).val⟫_ℝ ∧ 0 ≤ ⟪E.q, (η x).val⟫_ℝ}

theorem continuous_cover (E : Axes N) : Continuous (cover E) :=
  continuous_pi fun x => E.continuous_fold.comp (continuous_apply x)

/-- The law of the environment. -/
def shade (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) :
    ProbabilityMeasure (SpinConfiguration N) := ν.map (cover E)

theorem sign_sq (b : Bool) : sign b ^ 2 = 1 := by cases b <;> simp [sign]

/-- Multiply both coordinates of a spin by signs. -/
def tint (E : Axes N) (b c : Bool) (v : Spin N) : Spin N :=
  ⟨E.join v.val (sign b * ⟪E.p, v.val⟫_ℝ) (sign c * ⟪E.q, v.val⟫_ℝ), by
    rw [mem_sphere_zero_iff_norm]
    refine E.norm_join v ?_
    rw [mul_pow, mul_pow, sign_sq, sign_sq, one_mul, one_mul, E.radius_sq]⟩

/-- Attach signs of both colours to an environment. -/
def paint (E : Axes N) (ω ζ : Site → Bool) (η : SpinConfiguration N) : SpinConfiguration N :=
  fun x => tint E (ω x) (ζ x) (η x)

/-- The conditional expectation given the environment. The two colours have
independent signs, each with positive exterior signs. -/
def quench (β s : ℝ) (E : Axes N) (F : SpinConfiguration N → ℝ) (σ : SpinConfiguration N) : ℝ :=
  ∫ ω, ∫ ζ, F (paint E ω ζ (cover E σ)) ∂(Frozen.law β s (amplitude E.q σ)).toMeasure
    ∂(Frozen.law β s (amplitude E.p σ)).toMeasure

/-- Rotate a spin by the angle θ from the first axis towards the second. -/
def swirl (E : Axes N) (θ : ℝ) (v : Spin N) : Spin N :=
  ⟨E.join v.val (⟪E.p, v.val⟫_ℝ * Real.cos θ - ⟪E.q, v.val⟫_ℝ * Real.sin θ)
      (⟪E.p, v.val⟫_ℝ * Real.sin θ + ⟪E.q, v.val⟫_ℝ * Real.cos θ), by
    rw [mem_sphere_zero_iff_norm]
    refine E.norm_join v ?_
    rw [E.radius_sq]
    linear_combination (⟪E.p, v.val⟫_ℝ ^ 2 + ⟪E.q, v.val⟫_ℝ ^ 2) * Real.cos_sq_add_sin_sq θ⟩

/-- Rotate the spin at one site. The derivative at θ = 0 is the quadrant
derivative, which takes the coordinates a and b to -b and a. -/
def swirlAt (E : Axes N) (x : Site) (θ : ℝ) (η : SpinConfiguration N) : SpinConfiguration N :=
  Function.update η x (swirl E θ (η x))

/-- A function of finitely many sites of the environment with continuous
quadrant derivatives. The derivatives need to exist only at inner angles. -/
structure IsSmooth (E : Axes N) (S : Finset Site) (G : SpinConfiguration N → ℝ)
    (D : Site → SpinConfiguration N → ℝ) : Prop where
  dependsOn : DependsOn G (S : Set Site)
  continuous : ContinuousOn G (covered E)
  continuous_deriv : ∀ x, ContinuousOn (D x) (covered E)
  outside : ∀ x ∉ S, ∀ η, D x η = 0
  deriv : ∀ x, ∀ η ∈ covered E, 0 < ⟪E.p, (η x).val⟫_ℝ → 0 < ⟪E.q, (η x).val⟫_ℝ →
    HasDerivAt (fun θ => G (swirlAt E x θ η)) (D x η) 0

/-- A function of the environment with integrable gradient, as a limit of local
smooth functions in mean. The gradients converge in mean summed over all sites. -/
structure HasGradient (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))
    (G : SpinConfiguration N → ℝ) (D : Site → SpinConfiguration N → ℝ) : Prop where
  measurable : AEStronglyMeasurable G (shade E ν).toMeasure
  measurable_deriv : ∀ x, AEStronglyMeasurable (D x) (shade E ν).toMeasure
  approximate : ∀ ε : ℝ≥0∞, 0 < ε → ∃ S G' D', IsSmooth E S G' D' ∧
    ∫⁻ η, ‖G η - G' η‖ₑ ∂(shade E ν).toMeasure ≤ ε ∧
      ∑' x, ∫⁻ η, ‖D x η - D' x η‖ₑ ∂(shade E ν).toMeasure ≤ ε

/-- The velocity M[d] N of a source d on the first colour. -/
def velocity (β s : ℝ) (E : Axes N) (Q : Finset Site) (d : Site → ℝ) (x : Site)
    (η : SpinConfiguration N) : ℝ :=
  marked β s (amplitude E.p η) Q d x * magnet β s (amplitude E.q η) x

end Environment

section Law

/-- Both colours have the same positive mean. With e = m / |m| and the axes
E.p = u, E.q = w this is the choice (e,u) = (e,w) = a / √2. -/
structure IsAligned (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) : Prop where
  positive : 0 < ⟪E.p, magnetization ν⟫_ℝ
  equal : ⟪E.p, magnetization ν⟫_ℝ = ⟪E.q, magnetization ν⟫_ℝ

variable (β s : ℝ) (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N))

/-- The signs of both colours are independent positive states given the environment. -/
def Disintegrates : Prop :=
  ∀ F : SpinConfiguration N → ℝ, Continuous F →
    ∫ σ, F σ ∂ν.toMeasure = ∫ σ, quench β s E F σ ∂ν.toMeasure

/-- The mean of the marked kernel is the two-point function on any unit axis
orthogonal to the magnetization, at zero field. -/
def KernelMean : Prop :=
  ∀ f : SpinSpace N, ‖f‖ = 1 → ⟪f, magnetization ν⟫_ℝ = 0 → ∀ x y,
    ∫ σ, kernel β 0 (amplitude E.p σ) x y ∂ν.toMeasure =
      ∫ σ, ⟪f, (σ x).val⟫_ℝ * ⟪f, (σ y).val⟫_ℝ ∂ν.toMeasure

/-- The transport of a finite source at zero field. The difference of the
coordinates is √2 times the coordinate on (E.q - E.p) / √2. -/
def Transports : Prop :=
  ∀ (Q : Finset Site) (d : Site → ℝ) (G : SpinConfiguration N → ℝ)
    (D : Site → SpinConfiguration N → ℝ), HasGradient E ν G D →
      Summable (fun x => ∫ η, velocity β 0 E Q d x η * D x η ∂(shade E ν).toMeasure) ∧
      ∑' x, ∫ η, velocity β 0 E Q d x η * D x η ∂(shade E ν).toMeasure =
        ∫ σ, G (cover E σ) * ∑ y ∈ Q, d y * ⟪E.q - E.p, (σ y).val⟫_ℝ ∂ν.toMeasure

end Law

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Color
end
