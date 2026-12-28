module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Probe.Trim
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Common.Stokes.Site

/-! The active lattice cells miss every marked position. The
remaining roots and all extra marks have exactly zero short
coefficients because the physical field is locally constant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External

open Critical NonGaussian MeasureTheory QFTInfra.Foundation
open Stress.Fixed (Observable)
open Stress.Fixed.Construction
open Mesh Posterior
open Mesh.Chain (Jet Label translation)
open Selection.Observation.Estimate.Ward.Detector (marks picked translate_change)
open Response (mesh)

open Mesh.Root (Nets Trim)
open Response.Flux (Flat field)
open Response.Root (Contains localTable anchor_error)
open Selection.Observation.Estimate.Discrete.Common
open Stress (position)

variable {I : Type} {m n : ℕ} {x v : Fin m → Point 2}
    {A : Stokes.Potential} {r : ℝ} {R : Finset Site}

structure Region (A : Stokes.Potential) (x v : Fin m → Point 2)
    (n : ℕ) (r : ℝ) (R : Finset Site) : Prop where
  marked : ∀ i, Flat (field (Stokes.velocity A)) (x i) r (v i)
  far : ∀ a ∈ R, ∀ i, 101 * r < ‖x i - position (mesh n) a‖
  flat : ∀ a ∉ R, ∃ y, Flat (field (Stokes.velocity A)) (position (mesh n) a) (2 * r) y

theorem rigid (T : Grid.Table I) {y : Point 2} (hr : r ≤ 1 / 4)
    (hf : Flat (field (Stokes.velocity A)) (T.pos T.root) r y) :
    Rigid T (Stokes.motion A) (Stokes.boundary A) r := by
  have h (i : I) (hi : Interaction.radius (T.pos i - T.pos T.root) ≤ r) :
      ‖T.pos i - T.pos T.root‖ ≤ r :=
    (Collision.norm_le_radius _).trans hi
  have pair (i j : I) (hi : ‖T.pos i - T.pos T.root‖ ≤ r)
      (hj : ‖T.pos j - T.pos T.root‖ ≤ r) :
      Interaction.radius (T.pos i - T.pos j) ≤ 1 := by
    refine (Collision.Ring.radius_le_two_norm _).trans ?_
    have hu := norm_sub_le_norm_sub_add_norm_sub (T.pos i) (T.pos T.root) (T.pos j)
    rw [norm_sub_rev (T.pos T.root)] at hu
    linarith only [hu, hi, hj, hr]
  refine ⟨translation y, fun i hi => hf.jet _ (h i hi), ?_⟩
  intro i j k hi hj hk
  rw [Stokes.boundary_eq_triangle A _ _ _ (pair i j (h i hi) (h j hj))
    (pair i k (h i hi) (h k hk)) (pair j k (h j hj) (h k hk))]
  exact hf.flux (h i hi) (h j hj) (h k hk)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {i a : Site}

theorem Region.separated (g : Region A x v n r R) (hr : (mesh n).val ≤ r)
    (ha : a ∈ R) (hi : i ∈ N.single w a b) (j : Fin m) :
    100 * r < Interaction.radius (x j - (mesh n).val • N.point w (b,i)) := by
  have hu := norm_sub_le_norm_sub_add_norm_sub (x j) ((mesh n).val • N.point w (b,i))
    (position (mesh n) a)
  refine lt_of_lt_of_le ?_ (Collision.norm_le_radius _)
  linarith only [hu, anchor_error hi n, hr, g.far a ha j]

theorem Region.inactive (g : Region A x v n r R) (hr : (mesh n).val ≤ r)
    (ha : a ∉ R) (hi : i ∈ N.single w a b) :
    ∃ y, Flat (field (Stokes.velocity A)) ((mesh n).val • N.point w (b,i)) r y := by
  obtain ⟨y, hy⟩ := g.flat a ha
  refine ⟨y, fun p hp => hy p ?_⟩
  refine (norm_sub_le_norm_sub_add_norm_sub _ ((mesh n).val • N.point w (b,i)) _).trans ?_
  exact (add_le_add hp ((anchor_error hi n).trans hr)).trans_eq (two_mul r).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
