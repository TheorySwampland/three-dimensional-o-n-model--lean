module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Criterion

/-! # Transfer of harmonic factorization to the lattice pair -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff

open Tier (Space basis turn basis_unit basis_inner)
open Tier.Ward (Velocity quadratic)
open Gap.Free.Motion (fromChart weights pull original translated response)
open Gap.Free (moved)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {E : Type} [AddCommGroup E] [Module ℝ E] {P : System ν z n E}
    {Δ B : ℝ} {m : ℕ} {a : Fin m → Space} {V : Point 2 → Point 2}

local notation "p₀" => basis 2
open WardFlux.Single (localAction)
open Gap.Free.Reading (place labels correl injective_motion)

variable {S : LatticeFamily} {μ : FieldLaw 2} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2}
    {x y : P.carrier} {d : ℝ}

open Gap.Free.Motion (Generic from_injective from_to toChart)
open Gap.Free.Reading (reflected_limit)
open Gap.Free.Multipole (Silent)

/-- The only tests here are radial coefficients at an individual
magnetic collision. The pole at the opposite primary requires no tests. -/
def CollisionTest (F : Realization P Δ B) (x : P.carrier) : Prop :=
  ∀ {m : ℕ} (l : Fin m → Fin 2) (a : Fin m → Space),
    Gap.Free.Motion.Admissible p₀ a → Generic p₀ a →
      ∀ i, Silent (fun u => value F l x (F.symmetry.J p₀ x) (translated a (-a i + u)))

theorem continuous_difference (h : IsConformalScalingLimit ν S z μ M W K Δ)
    (F : Realization P Δ B) (l : Fin m → Fin 2) (x y : P.carrier) (c : ℝ)
    (ha : Gap.Free.Motion.Admissible p₀ a) :
    ContinuousAt (fun b => correl F.kernel (fun u : P.carrier => F.point u.val)
      F.spin l x y (fromChart p₀ ∘ b) - Gap.Free.product c K l (fromChart p₀ ∘ b)) a := by
  have hc := (tuple_smooth ha).continuousAt
  have hp : ContinuousAt
      (fun b : Fin m → Space => place (WithLp.ofLp ∘ (fromChart p₀ ∘ b))) a := by
    refine continuousAt_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => exact continuousAt_const
    | succ i =>
      cases i using Fin.cases with
      | zero => exact continuousAt_const
      | succ i => exact continuousAt_pi.mp hc i
  have hi := (WithLp.ofLp_injective 2).comp ((from_injective p₀).comp ha.injective)
  refine ContinuousAt.sub ?_ (((h.analytic m l _ hi).continuousAt.comp
    (f := fun b : Fin m → Space => WithLp.ofLp ∘ (fromChart p₀ ∘ b)) hc).const_mul c)
  exact (F.joint.analytic (labels (fun u : P.carrier => F.point u.val) F.spin l x y)
    (injective_motion ha)).continuousAt.comp
      (f := fun b : Fin m → Space => place (WithLp.ofLp ∘ (fromChart p₀ ∘ b))) hp

theorem word_eq (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3)
    (hp : F.action.Primary d x) (hl : F.action.laplace x = 0)
    (hs : CollisionTest F x) (l : Fin m → Fin 2) (ha : Gap.Free.Motion.Admissible p₀ a) :
    correl F.kernel (fun u : P.carrier => F.point u.val)
      F.spin l x (F.symmetry.J p₀ x) (fromChart p₀ ∘ a) =
      Gap.Free.product (P.quotient.plane 1 x x) K l (fromChart p₀ ∘ a) := by
  have hn : p₀ ≠ 0 := norm_ne_zero_iff.mp (by rw [basis_unit]; exact one_ne_zero)
  refine sub_eq_zero.mp (ha.extend_weighted (δ := Δ) hn
    (continuous_difference h F l x (F.symmetry.J p₀ x) _ ha) ?_)
  intro b hb hg
  have he := value_eq hν hS h ht F hx hp hl l hb hg (hs l b hb hg)
  rw [mul_sub,sub_eq_zero]
  exact he

theorem pair (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (ht : Current.BoundedTwist)
    (F : Realization P Δ B) (hx : x ∈ P.quotient.space 3)
    (hp : F.action.Primary d x) (hl : F.action.laplace x = 0)
    (hs : CollisionTest F x) :
    PairFactor ν z (P.quotient.source x) (reflected (P.quotient.source x))
      (fun j => twice ⌊(1/2 : ℝ) * n j⌋₊) (PointSource.image (1/2)) (P.quotient.plane 1 x x) := by
  intro k l ζ hζ h₀ hy ξ hξ
  have ha := Gap.Free.admissible hζ h₀ hy
  have he := word_eq hν hS h ht F hx hp hl hs l ha
  have hz : fromChart p₀ ∘ (toChart p₀ ∘ (Gap.Free.point ∘ ζ)) = Gap.Free.point ∘ ζ :=
    funext fun _ => from_to _ _
  rw [hz] at he
  have h₁ := reflected_limit F x l ζ hζ h₀ hy ξ hξ
  have h₂ : Tendsto (fun j => ∫ σ, spinWord z (mesh (n j)) l (ξ j) σ ∂ν.toMeasure)
      atTop (𝓝 (K k l ζ)) := by
    simpa only [spinWord,Finset.prod_mul_distrib,Fin.prod_const,integral_const_mul,
      spinMoment,Function.comp_apply] using!
      spinKernelLimit_of_conformal hν hS h k l ζ hζ (mesh ∘ n)
        (mesh_vanishing.comp F.readings.growing) ξ hξ
  rw [he] at h₁
  change Tendsto _ atTop (𝓝 (P.quotient.plane 1 x x * K k l ζ)) at h₁
  simpa only [sub_self] using! h₁.sub (h₂.const_mul (P.quotient.plane 1 x x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
