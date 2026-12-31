module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Mixed.Diagonal.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Observable.Project
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Support
import Mathlib.Tactic.Ring

/-! Reflection positivity of a finite family of local scalar insertions about the actual diagonal lattice plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Diagonal

open Filter MeasureTheory
open Critical NonGaussian Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point Config)
open Stress.Fixed.Construction.Response (mesh mesh_vanishing mesh_val)
open Peak.Wall (terminal tendsto_terminal)
open QFTInfra.LatticeMaximalCorrelation (Normal diagonalReflection)
open QFTInfra.LatticeMaximalCorrelation renaming translate → moveSpin
open scoped Topology Classical

variable {k : Fin 3} {u : Ultrafilter ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {t : ℕ → ℝ} {X : ℕ → Observable} {ι : Type} [Fintype ι]

theorem pair_positive {Y : Observable} {n : ℕ} (hk : k ≠ 2)
    (hν : IsFreeBoundaryState betaChi ν) (hy : IsBoundedObservable Y)
    (hs : DependsOn Y (box n : Set Site)) (hc : WallFilter.Scalar Y)
    (c : ι → ℝ) (w : ι → Site) (hw : ∀ i, (2:ℤ)*n ≤ (plane hk).ht (w i)) :
    0 ≤ ∑ i, ∑ j, c i*c j *
      ∫ σ, Y (moveSpin ((plane hk).mirror 0 (w j)) σ) *
        Y (moveSpin (w i) σ) ∂ν.toMeasure := by
  let F : Observable := fun σ => ∑ i, c i*Y (moveSpin (w i) σ)
  let S : Set Site := ⋃ i, (w i + ·) '' (box n : Set Site)
  have hf : IsBoundedObservable F :=
    IsBoundedObservable.sum (fun i σ => c i*Y (moveSpin (w i) σ))
      (fun i => (hy.translate (w i)).smul _)
  have hS : S.Finite := Set.finite_iUnion fun i => (box n).finite_toSet.image _
  have hd : DependsOn F S := by
    intro σ τ e
    refine Finset.sum_congr rfl fun i _ => congrArg (c i*·) (hs ?_)
    intro z hz
    exact e (w i+z) (Set.mem_iUnion.mpr ⟨i,z,hz,rfl⟩)
  have hr : S ⊆ {x | 0 ≤ (plane hk).ht x} := by
    intro x hx
    obtain ⟨i,z,hz,rfl⟩ := Set.mem_iUnion.mp hx
    change 0 ≤ (plane hk).ht (w i+z)
    have hh := hw i
    have h₁ := (Displacement.coord_le (show z ∈ box n from hz) 2).1
    have h₂ := (Displacement.coord_le (show z ∈ box n from hz) k).1
    simp only [plane,Normal.diag_ht,one_mul,Pi.add_apply] at hh ⊢
    omega
  obtain ⟨C,hC⟩ := hf.2
  have hp := (plane hk).mirror_positive (Threshold.reflected hν).1 0 S hS hr F
    ⟨hf.1,MemLp.of_bound hf.1.aestronglyMeasurable C
      (.of_forall fun σ => by simpa only [Real.norm_eq_abs] using hC σ),hd⟩
  have he (σ : SpinConfiguration 2) (i : ι) :
      Y (moveSpin (w i) (σ ∘ (plane hk).mirror 0)) =
        Y (moveSpin ((plane hk).mirror 0 (w i)) σ) := by
    rw [mirror_lattice]
    have hh : moveSpin (w i) (σ ∘ lattice (Equiv.swap 2 k) (sign k)) =
        moveSpin (lattice (Equiv.swap 2 k) (sign k) (w i)) σ ∘ lattice (Equiv.swap 2 k) (sign k) :=
      funext fun z => congrArg σ (lattice_add _ _ _ _)
    rw [hh]
    exact hc.cubic _ _ _
  let G (i j : ι) (σ : SpinConfiguration 2) :=
    c i*c j*(Y (moveSpin ((plane hk).mirror 0 (w j)) σ) * Y (moveSpin (w i) σ))
  have hi (i j) : Integrable (G i j) ν.toMeasure :=
    ((((hy.translate _).mul (hy.translate _)).smul (c i*c j)).integrable ν)
  have ht (σ : SpinConfiguration 2) :
      F σ * F (σ ∘ (plane hk).mirror 0) = ∑ i, ∑ j, G i j σ := by
    simp only [F,he]
    rw [Finset.sum_mul]
    simp only [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    unfold G
    ring
  refine hp.trans_eq ?_
  change (∫ σ, F σ * F (σ ∘ (plane hk).mirror 0) ∂ν.toMeasure) = _
  rw [funext ht,integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => hi i j]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact integral_const_mul _ _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Mixed.Diagonal
end
