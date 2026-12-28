module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Free.Physical.Split

/-!
# The exterior word as a reflected row

The index used by the inner spin is occupied in the exterior by
the second tower insertion. Its configuration remains separated even
at vanishing inner radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction Construction
open Construction.Response (mesh mesh_vanishing)
open Tier (Space basis)
open scoped Topology InnerProductSpace ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {n : ℕ → ℕ} {ι E : Type} {Y : ι → PointSource n} {H : PointSource.Collection ι}
    {θ : ι → ι} {Δ B : ℝ} {k m : ℕ}

open Multipole.Jet (Section Good)
open Tower.Charge (Realization)
open Tower.Charge.Chart (value)
local notation "p₀" => basis 2
local notation "e₂" => (axis (d := 2) 2)

variable [AddCommGroup E] [Module ℝ E] {P : Tower.System ν z n E}
    {v w : Point 2} (F : Realization P Δ B)

variable {a : Fin m → Space} {i : Fin m}

structure Exterior (i : Fin m) (a : Fin m → Space) : Prop where
  distinct : Function.Injective (tail i a)
  above : ∀ j, 1/2 < tail i a j 2

theorem exterior (ha : Function.Injective a) (hp : ∀ j, a j ≠ -p₀)
    (ho : ∀ j, j ≠ i → 1 < ‖a j‖) : Exterior i a where
  distinct := by
    intro j k he
    unfold tail at he
    by_cases hj : j = i
    · subst j
      rw [Function.update_self] at he
      by_contra hk
      rw [Function.update_of_ne (Ne.symm hk)] at he
      exact center_ne_axis (v := (a k).ofLp) (hp k) he.symm
    rw [Function.update_of_ne hj] at he
    by_cases hk : k = i
    · subst k
      rw [Function.update_self] at he
      exact (center_ne_axis (v := (a j).ofLp) (hp j) he).elim
    rw [Function.update_of_ne hk] at he
    exact ha ((WithLp.ofLp_injective 2) (center_injective he))
  above := by
    intro j
    by_cases hj : j = i
    · subst j
      simp [tail,axis]
      norm_num
    rw [tail,Function.update_of_ne hj]
    refine above ?_
    rw [← norm_point]
    exact ho j hj

theorem near_exterior (ho : ∀ j, j ≠ i → 1 < ‖a j‖) :
    ∀ᶠ b in 𝓝 a, Motion.Admissible p₀ b → Exterior i b := by
  have h : ∀ᶠ b in 𝓝 a, ∀ j, j ≠ i → 1 < ‖b j‖ := by
    refine eventually_all.mpr fun j => ?_
    by_cases hj : j = i
    · exact .of_forall fun _ h => (h hj).elim
    have hc : ContinuousAt (fun b : Fin m → Space => ‖b j‖) a :=
      (continuous_apply j).norm.continuousAt
    exact (hc.eventually (Ioi_mem_nhds (ho j hj))).mono fun _ h _ => h
  exact h.mono fun _ h hb => exterior hb.injective hb.pole h

def outerRow (l : Fin m → Fin 2) (y : P.carrier) (ha : Exterior i a) : Row F.Label where
  count := m
  letter := F.mirror ∘ letters F l i y
  center := flip ∘ tail i a
  distinct := flip_involutive.injective.comp ha.distinct
  below := by
    intro j
    rw [Function.comp_apply,flip_last]
    linarith only [ha.above j]

theorem smooth_project (j : Fin m) :
    ContDiff ℝ ∞ (fun b : Fin m → Space => (b j).ofLp) :=
  Tower.point.toContinuousLinearMap.contDiff.comp (contDiff_apply ℝ _ j)

theorem smooth_position {j : Fin m} (hp : a j ≠ -p₀) :
    ContDiffAt ℝ ∞ (fun b : Fin m → Space => center (b j).ofLp) a := by
  have h := (smooth_center (v := (a j).ofLp) hp).comp a (smooth_project j).contDiffAt
  exact h

theorem smooth_tail (i : Fin m) (hp : ∀ j, a j ≠ -p₀) :
    ContDiffAt ℝ ∞ (tail i) a := by
  refine contDiffAt_pi.mpr fun j => ?_
  by_cases hj : j = i
  · subst j
    rw [show (fun b => tail i b i) = fun _ => e₂ from funext fun _ => Function.update_self ..]
    exact contDiffAt_const
  rw [show (fun b => tail i b j) = fun b => center (b j).ofLp from
    funext fun _ => Function.update_of_ne hj ..]
  exact smooth_position (hp j)

theorem smooth_reflected (i : Fin m) (hp : ∀ j, a j ≠ -p₀) :
    ContDiffAt ℝ ∞ (fun b => flip ∘ tail i b) a := by
  refine contDiffAt_pi.mpr fun j => ?_
  exact smooth_flip.contDiffAt.comp _ (contDiffAt_pi.mp (smooth_tail i hp) j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Free.Physical
end
