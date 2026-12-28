module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Polarization
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Visitor.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Compact.Continuous

/-!
# Positive-width words on nested shells

The uncontracted stress terms are finite expansions in magnetic words.
For any sufficiently small positive widths, all configurations in
these expansions are separated, uniformly over the unit shells.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor

open Critical
open Critical.Interaction hiding radius
open QFTInfra.Foundation
open QFTInfra.CFT hiding special
open Insertion.Radial Filter MeasureTheory
open scoped Topology ContDiff

open NonGaussian Scaling Construction
open Construction.Response (mesh mesh_val mesh_vanishing)
open QFTInfra.Field.CorrelationFunction
open Sphere (PlaneWord)
open scoped Classical

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : Spacing → Spacing}
    {G : ScalarStressKernel 2 (Fin 2)} {c : Part} {Δ B ρ : ℝ}
    {n : ℕ → ℕ} {V : Local c n} {k m : ℕ}
    {bs : List (Point 2)} {u : Config 2 k} {w : Fin k → ℝ} {y : Config 2 m}

def split (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B : ℝ) : Split :=
  fun bs ρ w u =>
    Compact.split G c Δ B bs.length (polarization bs u) (sites ρ u) w

theorem split_empty (G : ScalarStressKernel 2 (Fin 2)) (c : Part) (Δ B ρ : ℝ)
    (w : Fin 0 → ℝ) (u : Config 2 0) :
    split G c Δ B [] ρ w u = fun _ l => target G c l := by
  rfl

theorem clear_sites (hρ : 0 < ρ) (hu : u ∈ shell k)
    (hw : ∀ i, w i ∈ Set.Ioo 0 (width k ρ)) (hy : Exterior ρ y) :
    Compact.Clear (sites ρ u) w y := by
  apply Compact.clear_of_gap hy.1 (fun i => (hw i).1)
  · intro i
    linarith only [(hw i).1,(hw i).2,sites_lower hρ hu i]
  · intro i j
    have hj : radius (y j) ≤ 2 * ‖y j‖ := Scaling.Collision.Ring.radius_le_two_norm _
    have he : ‖y j‖ ≤ dist (sites ρ u i) (y j) + ‖sites ρ u i‖ := by
      rw [dist_comm,dist_eq_norm]
      exact norm_le_norm_sub_add _ _
    have hv : ‖sites ρ u i‖ ≤ ρ/32 := inner_le hρ hu i.succ
    linarith only [hρ,(hw i).2,width_small k hρ,hy.2 j,hj,he,hv]
  · intro i j hij
    have hi := inner_apart hρ hu (fun he => hij (Fin.succ_injective _ he) : i.succ ≠ j.succ)
    simp only [inner,withCenter,Fin.cons_succ] at hi
    linarith only [(hw i).1,(hw i).2,(hw j).2,hi]

theorem sites_continuous (k : ℕ) (ρ : ℝ) : Continuous (sites (k := k) ρ) :=
  continuous_pi fun i => (continuous_apply i).const_smul (scale i.val * ρ)

theorem split_continuous (hG : V.Profile ν z G) (hρ : 0 < ρ)
    {w : Fin bs.length → ℝ} (hw : ∀ i, w i ∈ Set.Ioo 0 (width bs.length ρ))
    (l : Fin m → Fin 2) (hy : Exterior ρ y) :
    ContinuousOn (fun u => split G c Δ B bs ρ w u m l y) (shell bs.length) := by
  intro u hu
  exact (Compact.split_tendsto hG (Δ := Δ) (B := B)
    ((polarization_continuous bs).continuousWithinAt)
    ((sites_continuous bs.length ρ).continuousWithinAt)
    tendsto_const_nhds (clear_sites hρ hu hw hy) l)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Visitor
end
