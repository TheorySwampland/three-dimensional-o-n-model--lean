module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Region

/-!
# Iterating the local magnetic Ward identity

The inner insertion is arbitrary. A preparation records earlier stress
fluxes inside a smaller sphere. Only the external magnetic tests are
differentiated. The independent large-sphere estimate is used before
differentiating the identity for the next step.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open Sphere (Reading)

/-- Unit-annulus integrands, ordered from outermost to innermost. The
overall fourth power of the common scale per slot is kept outside. -/
abbrev Mixed := (bs : List (Point 2)) → ℝ → Config 2 bs.length → Reading

/-- A further large-sphere flux at radius `L`, with all earlier
preparations fixed. -/
abbrev Remote := Point 2 → List (Point 2) → ℝ → ℝ → Reading

def prepare (Z : Mixed) (bs : List (Point 2)) (ρ : ℝ) : Reading :=
  fun m l y => ρ ^ (4 * bs.length) * ∫ u in shell bs.length, Z bs ρ u m l y

/-- One-step input from the separated stress kernel. The balance law
uses a fixed large sphere. Its vanishing at infinity is supplied
independently, with no uniform differentiation at infinity. -/
structure Ward (Δ R : ℝ) (F : Reading) (Z : Mixed) (J : Remote) : Prop where
  positive : 0 < R
  base : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∀ u, Z [] ρ u = F
  balance : ∀ (b : Point 2) (bs : List (Point 2)) (ρ : ℝ), 0 < ρ → ρ < R →
    ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Exterior ρ y →
    ∀ᶠ L : ℝ in atTop,
      J b bs ρ L m l y - prepare Z (b::bs) ρ m l y =
        differential Δ b (prepare Z bs (ρ/4) m l) y
  decay : ∀ (b : Point 2) (bs : List (Point 2)) (ρ : ℝ), 0 < ρ → ρ < R →
    ∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Exterior ρ y →
      Tendsto (fun L => J b bs ρ L m l y) atTop (𝓝 0)

variable {Δ R ρ : ℝ} {F : Reading} {Z : Mixed} {J : Remote}
    {m : ℕ} {y : Config 2 m}

theorem Ward.empty (h : Ward Δ R F Z J) (hρ : 0 < ρ) (hR : ρ < R) :
    prepare Z [] ρ = F := by
  funext m l y
  simp only [prepare, List.length_nil, mul_zero, pow_zero, one_mul, h.base ρ hρ hR,
    setIntegral_const, mass_zero, one_smul]

theorem Ward.step (h : Ward Δ R F Z J) (b : Point 2) (bs : List (Point 2))
    (hρ : 0 < ρ) (hR : ρ < R) (l : Fin m → Fin 2) (hy : Exterior ρ y) :
    differential Δ b (prepare Z bs (ρ/4) m l) y = -prepare Z (b::bs) ρ m l y := by
  have ht := (h.decay b bs ρ hρ hR l hy).sub_const (prepare Z (b::bs) ρ m l y)
  rw [zero_sub] at ht
  exact tendsto_nhds_unique tendsto_const_nhds
    (ht.congr' (h.balance b bs ρ hρ hR l hy))

/-- Formula (6). Each successive inner radius is a quarter of the
preceding outer radius. -/
theorem Ward.iterate (h : Ward Δ R F Z J) (bs : List (Point 2))
    (hρ : 0 < ρ) (hR : ρ < R) (l : Fin m → Fin 2) (hy : Exterior ρ y) :
    actions Δ bs (F m l) y = (-1:ℝ) ^ bs.length * prepare Z bs ρ m l y := by
  induction bs generalizing ρ y with
  | nil => simp [h.empty hρ hR]
  | cons b bs ih =>
    have he : actions Δ bs (F m l) =ᶠ[𝓝 y]
        ((-1:ℝ) ^ bs.length) • prepare Z bs (ρ/4) m l := by
      filter_upwards [(hy.shrink hρ).neighborhood] with x hx
      exact ih (by positivity) (by linarith) hx
    rw [actions_cons, differential_congr Δ b he, differential_smul, h.step b bs hρ hR l hy,
      List.length_cons, pow_succ]
    ring

theorem Ward.abs_iterate (h : Ward Δ R F Z J) (bs : List (Point 2))
    (hρ : 0 < ρ) (hR : ρ < R) (l : Fin m → Fin 2) (hy : Exterior ρ y) :
    |actions Δ bs (F m l) y| =
      ρ ^ (4*bs.length) * |∫ u in shell bs.length, Z bs ρ u m l y| := by
  rw [h.iterate bs hρ hR l hy, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    prepare, abs_mul, abs_of_pos (pow_pos hρ _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
