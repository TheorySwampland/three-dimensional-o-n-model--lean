module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Successive
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Region

/-!
# Contracting one active stress insertion at a time

Each additional shell acts on an already fixed finite magnetic word.
The contraction on that shell and its derivatives are the only
positive-width limits assumed. All subsequent estimates use successive
limits and require no simultaneous zero-width mixed stress kernel.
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

/-- A finite-width integrand on unit shells. Index zero is outermost. -/
abbrev Split := (bs : List (Point 2)) → ℝ → (Fin bs.length → ℝ) →
  Config 2 bs.length → Reading

def flux (Z : Split) (bs : List (Point 2)) (ρ : ℝ) (w : Fin bs.length → ℝ) : Reading :=
  fun m l y => ρ ^ (4 * bs.length) * ∫ u in shell bs.length, Z bs ρ w u m l y

variable {m : ℕ} {Δ R ρ : ℝ} {F : Reading} {Z : Split} {y : Config 2 m}

theorem actions_append (Δ : ℝ) (ds : List (Point 2)) (b : Point 2) (G : Config 2 m → ℝ) :
    actions Δ (ds ++ [b]) G = actions Δ ds (differential Δ b G) := by
  simp only [actions,List.foldr_append,List.foldr_cons,List.foldr_nil]

theorem actions_congr (Δ : ℝ) (ds : List (Point 2)) {G H : Config 2 m → ℝ}
    (he : G =ᶠ[𝓝 y] H) : actions Δ ds G y = actions Δ ds H y := by
  induction ds generalizing y with
  | nil => exact he.eq_of_nhds
  | cons b ds ih =>
    exact differential_congr Δ b (he.eventuallyEq_nhds.mono fun _ h => ih h)

theorem actions_smul (Δ : ℝ) (ds : List (Point 2)) (t : ℝ) (G : Config 2 m → ℝ) :
    actions Δ ds (t • G) = t • actions Δ ds G := by
  induction ds with
  | nil => rfl
  | cons b ds ih =>
    rw [actions_cons, actions_cons, ih]
    exact funext (differential_smul Δ b t _)

/-- The single active insertion hypothesis. The fixed inner widths
may have arbitrarily different sizes. The contraction identity is
used only for the external magnetic legs. -/
structure Single (Δ R : ℝ) (F : Reading) (Z : Split) : Prop where
  positive : 0 < R
  base : ∀ ρ : ℝ, 0 < ρ → ρ < R → ∀ w u, Z [] ρ w u = F
  step : ∀ (b : Point 2) (bs : List (Point 2)) (ρ : ℝ), 0 < ρ → ρ < R →
    ∀ᶠ w in successive bs.length, ∃ H : Reading,
      (∀ {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Exterior ρ y →
        differential Δ b (flux Z bs (ρ/4) w m l) y = -H m l y) ∧
      ∀ (ds : List (Point 2)) {m : ℕ} (l : Fin m → Fin 2) {y : Config 2 m}, Exterior ρ y →
        Tendsto (fun t => actions Δ ds (flux Z (b::bs) ρ (Fin.cons t w) m l) y)
          (𝓝[>] (0:ℝ)) (𝓝 (actions Δ ds (H m l) y))

theorem Single.empty (h : Single Δ R F Z) (hρ : 0 < ρ) (hR : ρ < R)
    (w : Fin 0 → ℝ) : flux Z [] ρ w = F := by
  funext m l y
  simp only [flux, List.length_nil, mul_zero, pow_zero, one_mul, h.base ρ hρ hR,
    setIntegral_const, mass_zero, one_smul]

theorem Single.contract (h : Single Δ R F Z) (ds : List (Point 2))
    (b : Point 2) (bs : List (Point 2)) (hρ : 0 < ρ) (hR : ρ < R)
    (l : Fin m → Fin 2) (hy : Exterior ρ y) :
    ∀ᶠ w in successive bs.length,
      Tendsto (fun t => actions Δ ds (flux Z (b::bs) ρ (Fin.cons t w) m l) y)
        (𝓝[>] (0:ℝ)) (𝓝 (-actions Δ (ds ++ [b]) (flux Z bs (ρ/4) w m l) y)) := by
  filter_upwards [h.step b bs ρ hρ hR] with w hw
  obtain ⟨H,hH,hc⟩ := hw
  have he : H m l =ᶠ[𝓝 y] ((-1:ℝ) • differential Δ b (flux Z bs (ρ/4) w m l)) := by
    filter_upwards [hy.neighborhood] with x hx
    rw [Pi.smul_apply,smul_eq_mul,hH l hx,neg_one_mul,neg_neg]
  specialize hc ds l hy
  rw [actions_congr Δ ds he,actions_smul,Pi.smul_apply,smul_eq_mul,neg_one_mul] at hc
  rw [actions_append]
  exact hc

theorem Single.iterate_derivatives (h : Single Δ R F Z)
    (ds bs : List (Point 2)) (hρ : 0 < ρ) (hR : ρ < R)
    (l : Fin m → Fin 2) (hy : Exterior ρ y) :
    Tendsto (fun w => actions Δ ds (flux Z bs ρ w m l) y)
      (successive bs.length) (𝓝 ((-1:ℝ)^bs.length * actions Δ ds (actions Δ bs (F m l)) y)) := by
  induction bs generalizing ds ρ with
  | nil =>
    simp only [List.length_nil, h.empty hρ hR, actions_nil, pow_zero, one_mul]
    exact tendsto_const_nhds
  | cons b bs ih =>
    refine tendsto_step ?_ (h.contract ds b bs hρ hR l hy)
    have ht := (ih (ds ++ [b]) (by positivity) (by linarith) (hy.shrink hρ)).neg
    rw [List.length_cons, pow_succ, mul_neg_one, neg_mul, actions_cons]
    simpa only [actions_append] using ht

/-- The successive contraction identity. A new width is sent to zero
before any width inside it. -/
theorem Single.iterate (h : Single Δ R F Z) (bs : List (Point 2))
    (hρ : 0 < ρ) (hR : ρ < R) (l : Fin m → Fin 2) (hy : Exterior ρ y) :
    Tendsto (fun w => flux Z bs ρ w m l y) (successive bs.length)
      (𝓝 ((-1:ℝ)^bs.length * actions Δ bs (F m l) y)) :=
  h.iterate_derivatives [] bs hρ hR l hy

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
