module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Clear

/-!
# Continuity of the positive-width mixed kernel

All template matrices, centers and magnetic positions may vary.
Only the finite magnetic endpoint configurations need to be separated.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact

open Critical NonGaussian Scaling Filter MeasureTheory QFTInfra.Foundation
open Critical.Interaction hiding radius
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction
open Construction Construction.ContactGrid
open Construction.Response (mesh mesh_val mesh_vanishing)
open scoped Topology ContDiff
open Insertion.Radial (Index color dir)
open Shell.Visitor (physical labels sites points)
open scoped InnerProductSpace

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {n : ℕ → ℕ} {Z : Local c n}
    {k m : ℕ} {Δ B : ℝ} {ξ : Fin k → Tensor} {δ : Fin k → ℝ}
    {X : Config 2 k} {Y : Config 2 m}

theorem continuous_coefficient (Δ B h : ℝ) (i : Index) :
    Continuous fun A : Tensor => Insertion.Radial.coefficient Δ B h A i := by
  have he := fun u v : Fin 3 => (continuous_id : Continuous (id : Tensor → Tensor)).matrix_elem u v
  have ht : Continuous fun A : Tensor => A.trace := continuous_finsetSum _ fun j _ => he j j
  exact continuous_const.mul (((ht.div_const 3).sub (he _ _)).add
    (continuous_const.mul (he _ _)))

theorem split_tendsto (hG : Z.Profile ν z G) {α : Type*} {f : Filter α}
    {A : α → Fin k → Tensor} {x : α → Config 2 k} {y : α → Config 2 m}
    (hξ : Tendsto A f (𝓝 ξ)) (hX : Tendsto x f (𝓝 X)) (hY : Tendsto y f (𝓝 Y))
    (hsep : Clear X δ Y) (l : Fin m → Fin 2) :
    Tendsto (fun j => split G c Δ B k (A j) (x j) δ m l (y j)) f
      (𝓝 (split G c Δ B k ξ X δ m l Y)) := by
  induction k generalizing m with
  | zero =>
    rw [Clear] at hsep
    exact (hG.analytic_target l hsep).continuousAt.tendsto.comp hY
  | succ k ih =>
    rw [Clear] at hsep
    simp only [split]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have hv := (tendsto_pi_nhds.mp hX 0)
    refine (((continuous_coefficient Δ B (Real.sqrt 2 * δ 0) i).tendsto (ξ 0)).comp
      (tendsto_pi_nhds.mp hξ 0)).mul ?_
    have hξ' : Tendsto (fun j => Fin.tail (A j)) f (𝓝 (Fin.tail ξ : Fin k → Tensor)) :=
      tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mp hξ u.succ
    have hX' : Tendsto (fun j => Fin.tail (x j)) f (𝓝 (Fin.tail X : Config 2 k)) :=
      tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mp hX u.succ
    have hY' : Tendsto (fun j => points (δ 0) (x j 0, y j) i) f (𝓝 (points (δ 0) (X 0,Y) i)) :=
      Stencil.tendsto_cons (hv.add_const _) (Stencil.tendsto_cons (hv.sub_const _) hY)
    exact ih hξ' hX' hY' (hsep i) (labels l i)

theorem split_continuousAt (hG : Z.Profile ν z G) (hsep : Clear X δ Y)
    (l : Fin m → Fin 2) (ξ : Fin k → Tensor) (Δ B : ℝ) :
    ContinuousAt (fun p : (Fin k → Tensor) × Config 2 k × Config 2 m =>
      split G c Δ B k p.1 p.2.1 δ m l p.2.2) (ξ, X, Y) :=
  split_tendsto hG continuousAt_fst continuousAt_snd.fst continuousAt_snd.snd hsep l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
