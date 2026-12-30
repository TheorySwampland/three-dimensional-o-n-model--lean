module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Direction
import Mathlib.Tactic.Ring

/-! The central commutator contains both neighboring values of
the velocity. Their exchanged order supplies the sign of the
normal direction under a cubic reflection. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux

open Filter MeasureTheory Real Set
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame Entries)
open Selection.Speed (spacing)
open Selection.Observation.Estimate.Discrete (Raw tensor)
open WallFilter (Polar Scalar Reading)
open scoped Topology

open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open Mesh.Grid.Cube (sites)
open Displacement (step)

variable (F : Frame) (p : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool)

theorem sites_add (z w : Site) : sites p a (z + w) = sites p a z + sites p a w := by
  funext i
  change Stress.direction (a i) * (z (p i) + w (p i)) = Stress.direction (a i) * z (p i) +
    Stress.direction (a i) * w (p i)
  rw [mul_add]

theorem sites_sub (z w : Site) : sites p a (z - w) = sites p a z - sites p a w := by
  funext i
  change Stress.direction (a i) * (z (p i) - w (p i)) = Stress.direction (a i) * z (p i) -
    Stress.direction (a i) * w (p i)
  rw [mul_sub]

theorem sites_step (i : Fin 3) : sites p a (step (p i)) = if a i then step i else -step i := by
  funext j
  change Stress.direction (a j) * step (p i) (p j) = _
  by_cases h : i = j
  · subst j
    cases he : a i <;> simp [Stress.direction]
  cases he : a i <;> simp [Displacement.step_other h, Displacement.step_other (p.injective.ne h)]

theorem surface_cubic (u : ℝ) (k j i : Fin 3) (z : Site) :
    Count.commutator (spacing F.t) (p i) (F.clip u) (speed F (p k) (p j)) z =
      (Stress.direction (a k) : ℝ) * (Stress.direction (a j) : ℝ) * (Stress.direction (a i) : ℝ) *
        Count.commutator (spacing F.t) i (F.clip u) (speed F k j) (sites p a z) := by
  let w := sites p a z
  have hp : F.clip u (z + step (p i)) = F.clip u (w + sites p a (step (p i))) := by
    rw [← clip_cubic F p a u (z + step (p i)), sites_add]
  have hm : F.clip u (z - step (p i)) = F.clip u (w - sites p a (step (p i))) := by
    rw [← clip_cubic F p a u (z - step (p i)), sites_sub]
  rw [Count.commutator_eq, Count.commutator_eq, hp, hm, speed_cubic F p a,
    speed_cubic F p a, sites_add, sites_sub, clip_cubic, sites_step]
  cases a i <;> simp [w, show Stress.direction true = 1 by rfl,
    show Stress.direction false = -1 by rfl, sub_eq_add_neg] <;> ring

theorem corrected_cubic {U : Raw} (hc : CubicTensor U) (hA : Scalar F.A)
    (σ : SpinConfiguration 2) (i j : Fin 3) :
    Count.corrected (spacing F.t) U F.A (p i) (p j) (σ ∘ sites p a) =
      (Stress.direction (a i) : ℝ) * (Stress.direction (a j) : ℝ) *
        Count.corrected (spacing F.t) U F.A i j σ := by
  have h₁ : U (σ ∘ sites p a) (p i) (p j) =
      (Stress.direction (a i) : ℝ) * (Stress.direction (a j) : ℝ) * U σ i j := by
    simpa only [p.symm_apply_apply] using! hc σ p a (p i) (p j)
  have h₂ : F.A (σ ∘ sites p a) = F.A σ := hA.cubic σ p a
  by_cases h : i = j
  · subst j
    simp only [Count.corrected, Selection.Observation.Estimate.Discrete.tensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      ite_true, h₁, h₂]
    cases a i <;> norm_num [Stress.direction]
  simp only [Count.corrected, Selection.Observation.Estimate.Discrete.tensor, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    ite_eq_right h, ite_eq_right (p.injective.ne h), h₁, Pi.zero_apply, add_zero]
  ring


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
