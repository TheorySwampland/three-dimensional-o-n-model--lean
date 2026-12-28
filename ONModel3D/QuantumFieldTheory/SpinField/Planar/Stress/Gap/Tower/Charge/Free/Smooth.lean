module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Ward

/-! # Smoothness of the pulled-back magnetic word -/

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

open Gap.Free.Motion (exceptions)

theorem regular {t : Space} (ha : Function.Injective a) (ht : t ∉ exceptions p₀ a) :
    Gap.Free.Motion.Admissible p₀ (translated a t) := by
  classical
  rw [exceptions,Finset.mem_union,Finset.mem_image,Finset.mem_image] at ht
  refine ⟨fun i j he => ha (add_right_cancel he),?_,?_⟩
  · intro i he
    exact ht (.inl ⟨i,Finset.mem_univ _,(neg_eq_of_add_eq_zero_right he)⟩)
  intro i he
  exact ht (.inr ⟨i,Finset.mem_univ _,sub_eq_iff_eq_add.mpr
    ((add_comm t (a i)).trans he).symm⟩)

theorem from_smooth {x : Space} (hx : x ≠ -p₀) :
    ContDiffAt ℝ 2 (fromChart p₀) x := by
  have hn : x+p₀ ≠ 0 := fun h => hx (eq_neg_of_add_eq_zero_left h)
  have he : fromChart p₀ = fun a => p₀ - (‖a+p₀‖^2)⁻¹ • turn p₀ (a+p₀) :=
    funext from_formula
  rw [he]
  have hu : ContDiffAt ℝ 2 (fun a => a+p₀) x := contDiffAt_id.add contDiffAt_const
  exact contDiffAt_const.sub (((hu.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).smul
    ((turn p₀).toContinuousLinearEquiv.toContinuousLinearMap.contDiff.contDiffAt.comp _ hu))

theorem tuple_smooth (ha : Gap.Free.Motion.Admissible p₀ a) :
    ContDiffAt ℝ 2 (fun b : Fin m → Space => WithLp.ofLp ∘ (fromChart p₀ ∘ b)) a := by
  refine contDiffAt_pi.mpr fun j => ?_
  exact point.toContinuousLinearMap.contDiff.contDiffAt.comp a
    ((from_smooth (ha.pole j)).comp a (contDiff_apply _ _ j).contDiffAt)

theorem value_smooth (F : Realization P Δ B) (l : Fin m → Fin 2) (x y : P.carrier)
    (ha : Gap.Free.Motion.Admissible p₀ a) : ContDiffAt ℝ 2 (value F l x y) a := by
  have hw : ContDiffAt ℝ 2 (weights p₀ Δ) a := by
    unfold weights
    refine contDiffAt_prod fun i _ => ?_
    have hn : a i+p₀ ≠ 0 := fun h => ha.pole i (eq_neg_of_add_eq_zero_left h)
    have hi : ContDiffAt ℝ 2 (fun b : Fin m → Space => b i+p₀) a :=
      (contDiff_apply _ _ i).contDiffAt.add contDiffAt_const
    simp_rw [norm_weight]
    exact (hi.norm_sq ℝ).rpow_const_of_ne (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))
  have hp : ContDiffAt ℝ 2
      (fun b : Fin m → Space => place (WithLp.ofLp ∘ (fromChart p₀ ∘ b))) a := by
    refine contDiffAt_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => exact contDiffAt_const
    | succ i =>
      cases i using Fin.cases with
      | zero => exact contDiffAt_const
      | succ i => exact contDiffAt_pi.mp (tuple_smooth ha) i
  exact hw.mul ((F.joint.analytic (labels (fun u : P.carrier => F.point u.val) F.spin l x y)
    (injective_motion ha)).contDiffAt.comp a
      (f := fun b : Fin m → Space => place (WithLp.ofLp ∘ (fromChart p₀ ∘ b))) hp)

theorem response_smooth (F : Realization P Δ B) (l : Fin m → Fin 2) (x y : P.carrier)
    (ha : Function.Injective a) {t : Space} (ht : t ∉ exceptions p₀ a) :
    ContDiffAt ℝ 2 (fun u => value F l x y (translated a u)) t := by
  refine (value_smooth F l x y (regular ha ht)).comp t (f := translated a) ?_
  exact contDiffAt_pi.mpr fun _ => contDiffAt_const.add contDiffAt_id

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
