module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal.Hole
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Gain.Room
import UniqueCFT.Lattice.Report.Local
import Mathlib.Tactic.Linarith

/-! Conditional independence and actual spin supports for the two separated word tests. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal

open Finset
open Recovery.Layer.Band
open Recovery.Letter (Sensor Word)
open Stress.Fixed.Construction.Mesh.Root.Block (center tile width mem_move_box center_dist)
open UniqueCFT.Report (Law Reads)
open scoped Classical

variable {A : Type} {L N M : ℕ}

private theorem near_reads (h : N ≤ M) (f : Word A N → ℝ) :
    Reads (univ.filter fun j : ↥(box M) => j.val ∈ box N) (fun w => f (Tree.extract h w)) := by
  intro w z hz
  apply congrArg f
  funext j
  exact hz ⟨j.val, Critical.Cut.box_subset h j.property⟩ (mem_filter.mpr ⟨mem_univ _, j.property⟩)

private theorem remote_reads {R : ℝ} (u : Word A M → ℝ)
    (hu : ∀ w z, (∀ j, R ≤ ‖j.val‖ → w j = z j) → u w = u z) :
    Reads (univ.filter fun j : ↥(box M) => R ≤ ‖j.val‖) u :=
  fun w z hz => hu w z fun j hj => hz j (mem_filter.mpr ⟨mem_univ _, hj⟩)

variable [Fintype A]

theorem factor (P : Sensor A 0 L) (σ : SpinConfiguration 2) {R : ℝ}
    (h : N ≤ M) (hR : (N : ℝ) < R) (f : Word A N → ℝ) (u : Word A M → ℝ)
    (hu : ∀ w z, (∀ j, R ≤ ‖j.val‖ → w j = z j) → u w = u z) :
    (P.array M σ).mean (fun w => f (Tree.extract h w) * u w) =
      (P.array M σ).mean (fun w => f (Tree.extract h w)) * (P.array M σ).mean u := by
  refine Law.array_disjoint (near_reads h f) (remote_reads u hu) ?_ (fun j : ↥(box M) => P.read σ j.val)
  refine disjoint_left.mpr fun j hn hr => ?_
  exact (not_le_of_gt hR) ((mem_filter.mp hr).2.trans (Critical.mem_box_norm.mp (mem_filter.mp hn).2))

private theorem depends_of_reads (P : Sensor A 0 L) {I : Finset (↥(box M))} {D : Set Site}
    {f : Word A M → ℝ} (hf : Reads I f) (hD : ∀ j ∈ I, (tile 0 L j.val : Set Site) ⊆ D) :
    DependsOn (fun σ => (P.array M σ).mean f) D := by
  intro σ τ he
  apply Law.array_local hf
  intro j hj
  ext a
  exact P.support j.val a fun x hx => he x (hD j hj hx)

theorem remote_support (P : Sensor A 0 L) {R : ℝ} {D : ℕ}
    (hD : (D : ℝ) + L < (width L : ℝ) * R) (u : Word A M → ℝ)
    (hu : ∀ w z, (∀ j, R ≤ ‖j.val‖ → w j = z j) → u w = u z) :
    DependsOn (fun σ => (P.array M σ).mean u) (box D : Set Site)ᶜ := by
  refine depends_of_reads P (remote_reads u hu) fun j hj x hx => ?_
  change x ∉ box D
  intro hbox
  have hdist : ‖x - center 0 L j.val‖ ≤ (L : ℝ) := (mem_move_box _ _ _).mp hx
  have hcenter : ‖center 0 L j.val‖ = (width L : ℝ) * ‖j.val‖ := by
    simpa only [center, zero_add, smul_zero, dist_zero_right, sub_zero] using center_dist 0 L j.val 0
  have ht := norm_sub_norm_le (center 0 L j.val) x
  rw [norm_sub_rev, hcenter] at ht
  have hR := mul_le_mul_of_nonneg_left (mem_filter.mp hj).2 (Nat.cast_nonneg (width L))
  linarith only [hD, hdist, ht, hR, Critical.mem_box_norm.mp hbox]

theorem near_support (P : Sensor A 0 L) (h : N ≤ M) (f : Word A N → ℝ) :
    DependsOn (fun σ => (P.array M σ).mean (fun w => f (Tree.extract h w)))
      (box (Tree.combine N L) : Set Site) := by
  refine depends_of_reads P (near_reads h f) fun j hj x hx => ?_
  exact Chain.Gain.cell_inside (mem_filter.mp hj).2 hx

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Temporal
end
