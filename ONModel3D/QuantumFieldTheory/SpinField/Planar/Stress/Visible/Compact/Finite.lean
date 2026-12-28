module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Expand

/-!
# Positive-width lattice approximation against a local profile

The physical stress radii are held fixed during this limit. Both the
centers of the templates and all exterior magnetic sites can move.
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

theorem split_one (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ)
    (A : Tensor) (x : Point 2) (t : ℝ) (l : Fin m → Fin 2) (y : Config 2 m) :
    split G c Δ B 1 ![A] ![x] ![t] m l y =
      ∑ i : Index, Insertion.Radial.coefficient Δ B (Real.sqrt 2 * t) A i *
        target G c (labels l i) (points t (x, y) i) := by
  rw [split]
  rfl

theorem split_limit (hG : Z.Profile ν z G) (hn : Tendsto n atTop atTop)
    (ξ : Fin k → Tensor) (hδ : ∀ i, 0 < δ i)
    {x : ℕ → Fin k → Site} {y : ℕ → Fin m → Site}
    (hx : Tendsto (fun j => position (mesh (n j)) ∘ x j) atTop (𝓝 X))
    (hy : Tendsto (fun j => position (mesh (n j)) ∘ y j) atTop (𝓝 Y))
    (hsep : Clear X δ Y) (l : Fin m → Fin 2) :
    Tendsto (fun j => pairing ν (read Z z Δ B ξ (x j) δ j)
      (spinWord z (mesh (n j)) l (y j))) atTop (𝓝 (split G c Δ B k ξ X δ m l Y)) := by
  induction k generalizing m with
  | zero =>
    rw [Clear] at hsep
    simp only [read_zero, split]
    have hp := hG.presents.tendsto l y hsep hy (hG.analytic_target l hsep).continuousAt
    rw [one_mul] at hp
    exact hp
  | succ k ih =>
    rw [Clear] at hsep
    simp only [read_pairing_succ, split]
    refine tendsto_finsetSum Finset.univ fun i _ => ?_
    have ha : Vanishing (mesh ∘ n) := mesh_vanishing.comp hn
    have hr := Shell.Visitor.spread_tendsto ha (hδ 0)
    have hh := ((hr.const_mul (Real.sqrt 2)).const_mul 2).rpow_const
      (p := 2 * Δ - 3) (Or.inl (by have := hδ 0; positivity))
    refine (((hh.div_const 2).const_mul (-(3 * Δ) / (8 * Real.pi * B))).mul_const
      (weight (ξ 0) i.1 i.2.1)).mul ?_
    have hq : Tendsto (fun j => Shell.Visitor.locate (mesh (n j)) (x j 0, y j)) atTop
        (𝓝 (X 0, Y)) := (tendsto_pi_nhds.mp hx 0).prodMk_nhds hy
    have he := Shell.Visitor.tendsto_sites (q := fun j => (x j 0, y j)) hr hq i
    have ht : Tendsto (fun j => position (mesh (n j)) ∘ Fin.tail (x j)) atTop
        (𝓝 (Fin.tail X : Config 2 k)) :=
      tendsto_pi_nhds.mpr fun u => tendsto_pi_nhds.mp hx u.succ
    exact ih (Fin.tail ξ) (fun u => hδ u.succ) ht he (hsep i) (labels l i)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Compact
end
