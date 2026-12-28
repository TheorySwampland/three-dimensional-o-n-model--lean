module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Adjoins

/-!
# A linear action from individual charge representatives

A separating pairing determines each proposed image uniquely. Its
linearity in the input and in the velocity forces the corresponding
linearity of the images, including the rotation signs.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction
open Tier.Ward (Velocity)
open Grading (Action)
open scoped Topology ContDiff

variable {E : Type} [AddCommGroup E] [Module ℝ E] {ι : Type}
    {τ : Fin 3 × Fin 3 → ι} {H : PointSource.Collection ι}

/-- A single local charge produces the indicated label in every surrounding word. -/
def Represents (H : PointSource.Collection ι) (τ : Fin 3 × Fin 3 → ι)
    (ρ : E → ι) (v : Velocity) (x x' : E) : Prop :=
  ∀ {m : ℕ} (l : Fin m → ι) {y : Config 2 m},
    Function.Injective (withCenter y) → ∀ g : Point 2 → ℝ,
    ContDiff ℝ ∞ g → HasCompactSupport g → (g =ᶠ[𝓝 0] fun _ => 1) →
    (∀ i, g =ᶠ[𝓝 (y i)] fun _ => 0) →
      charge H τ (Fin.cons (ρ x) l) (withCenter y) v.field g =
        H (m+1) (Fin.cons (ρ x') l) (withCenter y)

variable {ρ : E → ι}

theorem action_of_represents
    (h : ∀ v x, ∃ x', Represents H τ ρ v x x')
    (f : E →ₗ[ℝ] E →ₗ[ℝ] ℝ) (hf : ∀ x, (∀ y, f x y = 0) → x = 0)
    (hl : ∀ y, ∃ L : (Point 2 → Point 2) →ₗ[ℝ] E →ₗ[ℝ] ℝ,
      ∀ v x x', Represents H τ ρ v x x' → f x' y = L v.field x) :
    ∃ A : Action E, Adjoins H τ ρ A := by
  choose u hu using h
  choose L hL using hl
  have sep {x x' : E} (he : ∀ y, f x y = f x' y) : x = x' := by
    refine sub_eq_zero.mp (hf _ fun y => ?_)
    rw [map_sub, LinearMap.sub_apply, he, sub_self]
  have he (v : Velocity) (x y : E) : f (u v x) y = L y v.field x :=
    hL y v x _ (hu v x)
  let U (v : Velocity) : Module.End ℝ E := {
    toFun := u v
    map_add' x y := by
      refine sep fun z => ?_
      rw [he, map_add f, LinearMap.add_apply, he, he, map_add]
    map_smul' a x := by
      refine sep fun z => ?_
      rw [he, RingHom.id_apply, map_smul f, LinearMap.smul_apply, he, map_smul] }
  have hu' (v : Velocity) (x y : E) : f (U v x) y = L y v.field x := he v x y
  have hz (i : Fin 3) : U (.M i i) = 0 := by
    have hv : (Velocity.M i i).field = 0 := by
      funext z
      rw [Velocity.rotation, sub_self]
      rfl
    refine LinearMap.ext fun x => hf _ fun y => ?_
    rw [hu', hv, map_zero, LinearMap.zero_apply]
  have hs (i j : Fin 3) : U (.M j i) = -U (.M i j) := by
    have hv : (Velocity.M j i).field = -(Velocity.M i j).field := by
      funext z
      rw [Pi.neg_apply, Velocity.rotation, Velocity.rotation, neg_sub]
    refine LinearMap.ext fun x => sep fun y => ?_
    rw [hu', hv, map_neg, LinearMap.neg_apply, LinearMap.neg_apply, map_neg,
      LinearMap.neg_apply, hu']
  let A : Action E := {
    D := U .D
    P := fun i => U (.P i)
    K := fun i => U (.K i)
    T := ![U (.M 1 2), U (.M 2 0), U (.M 0 1)] }
  have hall (v : Velocity) : v.act A = U v := by
    cases v with
    | D | P | K => rfl
    | M i j =>
      fin_cases i <;> fin_cases j <;> first | rfl | exact (hz _).symm | exact (hs _ _).symm
  refine ⟨A, ?_⟩
  intro v x
  rw [hall]
  exact hu v x

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge
end
