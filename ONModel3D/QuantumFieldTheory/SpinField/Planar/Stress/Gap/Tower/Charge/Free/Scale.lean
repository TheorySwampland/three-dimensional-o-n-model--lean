module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tower.Charge.Free.Primary

/-! # Finite dilations across the exceptional chart positions -/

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

variable {x y : P.carrier} {d s : ℝ}

/-- Perturb the whole magnetic word by a common transverse vector.
Every point on the positive scaling orbit then avoids both poles. -/
theorem regular_rays (ha : Function.Injective a) :
    ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ s : ℝ, 0 < s →
      Gap.Free.Motion.Admissible p₀ (s • translated a (r • basis 0)) := by
  have hz : ∀ᶠ r in 𝓝[>] (0:ℝ), ∀ i, a i 0 + r ≠ 0 := by
    refine eventually_all.mpr fun i => ?_
    by_cases h : a i 0 = 0
    · filter_upwards [self_mem_nhdsWithin] with r hr
      rw [h,zero_add]
      exact (show (0:ℝ) < r from hr).ne'
    have ht : Tendsto (fun r : ℝ => a i 0 + r) (𝓝[>] 0) (𝓝 (a i 0)) := by
      simpa using (show Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) from
        nhdsWithin_le_nhds).const_add (a i 0)
    exact ht.eventually_ne h
  filter_upwards [hz] with r hr s hs
  have h₀ (i) : (s • translated a (r • basis 0) i : Space) 0 ≠ 0 := by
    simpa [translated,Tier.basis,← mul_add] using mul_ne_zero hs.ne' (hr i)
  refine ⟨fun i j he => ha (add_right_cancel (smul_right_injective Space hs.ne' he)),?_,?_⟩
  · intro i he
    exact h₀ i (congrArg (fun z : Space => z 0) he)
  intro i he
  exact h₀ i ((congrArg (fun z : Space => z 0) he).trans (by simp [Tier.basis]))

theorem scale_regular (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : ∀ s : ℝ, 0 < s → Gap.Free.Motion.Admissible p₀ (s • a))
    (hp : F.action.Primary d x) (hq : F.action.Primary d y) (hs : 0 < s) :
    (s^Δ)^m * value F l x y (s • a) = value F l x y a := by
  let g (r : ℝ) := (r^Δ)^m * value F l x y (r • a)
  have h (r) (hr : r ∈ Set.Ioi (0:ℝ)) : HasDerivAt g 0 r :=
    primary_scale F l hp hq hr (ha r hr)
  have he : g s = g 1 := isOpen_Ioi.is_const_of_deriv_eq_zero isPreconnected_Ioi
    (fun r hr => (h r hr).differentiableAt.differentiableWithinAt)
    (fun {r} hr => (h r hr).deriv) hs one_pos
  simpa [g] using he

theorem scale (F : Realization P Δ B) (l : Fin m → Fin 2)
    (ha : Gap.Free.Motion.Admissible p₀ a) (hp : F.action.Primary d x)
    (hq : F.action.Primary d y) (hs : 0 < s)
    (ha' : Gap.Free.Motion.Admissible p₀ (s • a)) :
    (s^Δ)^m * value F l x y (s • a) = value F l x y a := by
  have ht : Tendsto (fun r : ℝ => translated a (r • basis 0)) (𝓝[>] 0) (𝓝 a) := by
    refine tendsto_pi_nhds.mpr fun i => ?_
    have hd : Tendsto (fun r : ℝ => r) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
    simpa only [zero_smul,add_zero] using! (hd.smul_const (basis 0)).const_add (a i)
  have h₁ := ((value_smooth F l x y ha').continuousAt.tendsto.comp (ht.const_smul s)).const_mul
    ((s^Δ)^m)
  have h₂ := (value_smooth F l x y ha).continuousAt.tendsto.comp ht
  refine tendsto_nhds_unique_of_eventuallyEq h₁ h₂ ?_
  filter_upwards [regular_rays ha.injective] with r hr
  exact scale_regular F l hr hp hq hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tower.Charge.Chart
end
