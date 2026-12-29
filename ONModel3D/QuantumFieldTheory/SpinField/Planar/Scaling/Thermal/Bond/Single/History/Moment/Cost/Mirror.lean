module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Resample
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Posterior.Definition
import ONModel3D.StatisticalMechanics.Stiffness.Window.Pure
import Mathlib.Tactic.Linarith

/-!
# The bond mirror is bounded by the inner spherical prediction

Resampling in the cube preserves the reflected pair. The mirror
pairing is bounded by its ordinary second moment, and the cube
contains the ball of the same integer radius.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment

open Critical MeasureTheory Filter StatisticalMechanics
open NonGaussian (betaChi)
open Stress.Fixed Stress.Fixed.Construction
open Displacement.Posterior
open Shell (mirror)
open scoped Topology
open QFTInfra.LatticeMaximalCorrelation (axisReflection)

variable {ν : State} {m k : ℕ}

theorem heat_local (ν : State) : Local 1 (Unit.U ν 0) := by
  refine ⟨.of_continuous (Unit.U ν 0).continuous,?_⟩
  refine (edge_depends ν 0).mono (Finset.coe_subset.mpr ?_)
  intro x hx
  rcases Finset.mem_insert.mp hx with rfl | h
  · exact WallGate.origin_mem 1
  rw [Finset.mem_singleton.mp h,zero_add]
  exact Fintype.mem_piFinset.mpr fun i => by
    by_cases hi : i = 0
    · subst i
      simp
    simp [Pi.single_eq_of_ne hi]

private theorem mirror_square_le (hν : IsFreeBoundaryState betaChi ν) {X : Stress.Fixed.Observable}
    (hx : IsBoundedObservable X) (k : ℕ) :
    mirror ν X k ^ 2 ≤ ∫ σ, X σ ^ 2 ∂ν.toMeasure := by
  let Y := fun σ => X (σ ∘ axisReflection 2 (2*k))
  have hy : IsBoundedObservable Y := Shell.flip_bounded hx 2 (2*k)
  have he : (∫ σ, Y σ ^ 2 ∂ν.toMeasure) = ∫ σ, X σ ^ 2 ∂ν.toMeasure :=
    Shell.integral_flip hν 2 (2*k) (hx.1.pow_const 2)
  let Z := fun σ => X σ * Y σ
  have hp : (∫ σ, Z σ ∂ν.toMeasure) ≤ ∫ σ, X σ ^ 2 ∂ν.toMeasure := by
    have h₁ : Integrable (fun σ => X σ ^ 2) ν.toMeasure := by
      simpa only [sq] using (hx.mul hx).integrable ν
    have h₂ : Integrable (fun σ => Y σ ^ 2) ν.toMeasure := by
      simpa only [sq] using (hy.mul hy).integrable ν
    have h := integral_mono (((hx.mul hy).integrable ν).const_mul 2) (h₁.add h₂)
      (show (fun σ => 2 * (X σ * Y σ)) ≤ (fun σ => X σ ^ 2) + (fun σ => Y σ ^ 2) from
        fun σ => by simpa only [Pi.add_apply,mul_assoc] using two_mul_le_add_sq (X σ) (Y σ))
    simp only [Pi.add_apply,integral_const_mul,integral_add h₁ h₂,he] at h
    linarith only [h]
  change Real.sqrt (∫ σ, Z σ ∂ν.toMeasure) ^ 2 ≤ _
  rw [Real.sq_sqrt']
  exact max_le hp (integral_nonneg fun _ => sq_nonneg _)

theorem square_le (hν : IsFreeBoundaryState betaChi ν) (m : ℕ) :
    (∫ σ, resample betaChi (box m) (Unit.U ν 0) σ ^ 2 ∂ν.toMeasure) ≤ D ν m ^ 2 := by
  let X := Unit.U ν 0
  let Y : C(SpinConfiguration 2,ℝ) := ⟨_,continuous_resample betaChi (box m) X⟩
  let Z := Bond.wall ν m 0
  have hb : ball (m:ℝ) ⊆ box m := by
    intro x hx
    simpa only [Nat.ceil_natCast] using (Finset.mem_filter.mp hx).1
  have he : (∫ σ, Z σ * Y σ ∂ν.toMeasure) = ∫ σ, Y σ ^ 2 ∂ν.toMeasure := by
    have hg := (NonGaussian.Threshold.state_of_free hν).gibbs
    have hh := exterior_pair hν (ball m) X Y (fun σ η => wall_fill_of_subset hb X σ η)
    simp_rw [show ∀ σ, Z σ = resample betaChi (ball m) X σ from wall_origin ν _]
    exact hh.symm.trans (Stiffness.Window.integral_mul_resample hg (box m) X)
  have h₁ : Integrable (fun σ => Z σ ^ 2) ν.toMeasure := (Z.continuous.pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h₂ : Integrable (fun σ => Y σ ^ 2) ν.toMeasure := (Y.continuous.pow 2).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h₃ : Integrable (fun σ => Z σ * Y σ) ν.toMeasure := (Z.continuous.mul Y.continuous).integrable_of_hasCompactSupport
    (μ := ν.toMeasure) (.of_compactSpace _)
  have h := integral_mono (h₃.const_mul 2) (h₁.add h₂)
    (show (fun σ => 2 * (Z σ * Y σ)) ≤ (fun σ => Z σ ^ 2) + (fun σ => Y σ ^ 2) from
      fun σ => by simpa only [Pi.add_apply,mul_assoc] using two_mul_le_add_sq (Z σ) (Y σ))
  simp only [Pi.add_apply,integral_const_mul,integral_add h₁ h₂,he] at h
  rw [D_sq]
  change (∫ σ, Y σ ^ 2 ∂ν.toMeasure) ≤ ∫ σ, Z σ ^ 2 ∂ν.toMeasure
  linarith only [h]

theorem mirror_le_D (hν : IsFreeBoundaryState betaChi ν) (hk : 2 ≤ k) :
    mirror ν (Unit.U ν 0) k ≤ D ν (k-1:ℕ) := by
  let m := k-1
  let X := Unit.U ν 0
  have hX := (heat_local ν).mono (show 1 ≤ m by unfold m; omega)
  have he : gibbsAverage (box m) X = resample betaChi (box m) X := by
    funext σ
    exact integral_updateLaw betaChi (box m) σ X
  rw [← Shell.mirror_resample hν (show m < k by unfold m; omega) hX.bounded hX.depends]
  apply le_of_sq_le_sq _ (norm_nonneg _)
  refine (mirror_square_le hν (hX.bounded.gibbsAverage _) k).trans ?_
  rw [he]
  exact square_le hν m

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.History.Moment
end
