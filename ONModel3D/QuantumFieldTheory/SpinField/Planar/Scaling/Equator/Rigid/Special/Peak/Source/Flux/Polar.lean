module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Flux.Cubic
import Mathlib.Tactic.Ring

/-! Reindex the surface sum by the exact signed permutation of
sites. The two tensor signs and the two surface signs cancel,
leaving precisely the vector sign of the chosen velocity. -/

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

open QFTInfra.LatticeMaximalCorrelation (shift)
open Mesh.Grid.Cube (sites direction_unit)
open WallFilter.Lattice (pair)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin

variable {F : Frame} {U : Raw} {u P : ℝ} {Z : Observable}

theorem row_cubic (hc : CubicTensor U) (hA : Scalar F.A)
    (p : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) (σ : SpinConfiguration 2)
    (u : ℝ) (k j i : Fin 3) :
    let Y (k j i : Fin 3) := pair (F.extent u+1)
      (Count.commutator (spacing F.t) i (F.clip u) (speed F k j))
      (Count.corrected (spacing F.t) U F.A i j)
    Y (p k) (p j) (p i) (σ ∘ sites p a) = (Stress.direction (a k) : ℝ) * Y k j i σ := by
  intro Y
  have he := OrderedPhase.Wall.signedPermutation_stable p _ (direction_unit a) (F.extent u+1)
  simp only [Y, pair, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_bij' (fun z _ => sites p a z) (fun z _ => (sites p a).symm z)
    (fun z hz => signedPermutation_mem_box p a hz) ?_
    (fun z _ => (sites p a).symm_apply_apply z) (fun z _ => (sites p a).apply_symm_apply z) ?_
  · intro z hz
    apply (he _).mp
    change sites p a ((sites p a).symm z) ∈ box (F.extent u+1)
    rwa [(sites p a).apply_symm_apply]
  intro z _
  have hm : moveSpin z (σ ∘ sites p a) = moveSpin (sites p a z) σ ∘ sites p a :=
    funext fun w => congrArg σ (sites_add p a z w)
  simp only [shift, Function.comp_apply, hm, surface_cubic F p a, corrected_cubic F p a hc hA]
  cases a i <;> cases a j <;> simp [show Stress.direction true = 1 by rfl,
    show Stress.direction false = -1 by rfl] <;> ring

theorem field_cubic (hc : CubicTensor U) (hA : Scalar F.A)
    (p : Equiv.Perm (Fin 3)) (a : Fin 3 → Bool) (σ : SpinConfiguration 2)
    (u : ℝ) (k : Fin 3) :
    field F U u (p k) (σ ∘ sites p a) = (Stress.direction (a k) : ℝ) * field F U u k σ := by
  simp only [field, Count.traction, Finset.sum_apply, Finset.mul_sum]
  refine Fintype.sum_equiv p.symm _ _ fun j => Fintype.sum_equiv p.symm _ _ fun i => ?_
  simpa only [p.apply_symm_apply] using row_cubic hc hA p a σ u k (p.symm j) (p.symm i)

theorem field_scalar (E : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (k : Fin 3) : IsScalarProbe (field F U u k) := by
  unfold field Count.traction
  refine IsScalarProbe.sum _ (fun j => ?_) _
  refine IsScalarProbe.sum _ (fun i => ?_) _
  exact Count.pair_scalar (E.scalar i j) _ _

theorem marked_polar (hc : CubicTensor U) (hA : Scalar F.A)
    (E : Entries (exp F.t) u P (Count.corrected (spacing F.t) U F.A))
    (hZ : Scalar Z) : Polar (marked F U u Z) := by
  refine ⟨fun i O σ τ he => congrArg₂ (· * ·) ((field_scalar E i).orthogonal O σ τ he)
    (hZ.invariant O σ τ he), ?_⟩
  intro σ p a i
  change field F U u (p i) (σ ∘ sites p a) * _ = _
  rw [field_cubic hc hA, hZ.cubic, mul_assoc]
  rfl


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Flux
end
