module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Region
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Root.Index

/-! Choose a deterministic outer radius covering all translated
local patches. Regroup the ordinary labels by their unique lattice
cell, without a multiplicity factor. -/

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

open Response.Root (cell mem_cell phaseIn radial_position)

variable {N : Nets} {b : Bool} {w : Nets.Sample} {R : Finset Site}
    {M Q h : ℝ} {n K : ℕ}

def Covers (N : Nets) (b : Bool) (w : Nets.Sample) (R : Finset Site) (M Q : ℝ) :=
  ∀ a ∈ R, ∀ i ∈ N.single w a b, Contains N.k M Q i

theorem Covers.reindex (f : Covers N b w R M Q) (G : Site → Site → ℝ) :
    (∑ a ∈ R, ∑ i ∈ N.single w a b, G a i) =
      ∑ j : Grid.Net.Index N.k Q, if N.anchor w (b,j.val) ∈ R then
        G (N.anchor w (b,j.val)) j.val else 0 := by
  have he (a : Site) (ha : a ∈ R) :
      (∑ j ∈ cell N b w Q a, G a j.val) = ∑ i ∈ N.single w a b, G a i := by
    refine Finset.sum_bij (fun j _ => j.val) (fun j hj => (mem_cell _ _ _ _ _ j).mp hj)
      (fun _ _ _ _ h' => Subtype.ext h') ?_ (fun _ _ => rfl)
    intro i hi
    exact ⟨(f a ha i hi).index, (mem_cell _ _ _ _ _ _).mpr hi, rfl⟩
  refine (Finset.sum_congr rfl (fun a ha => (he a ha).symm)).trans ?_
  simp only [Response.Root.cell, Finset.sum_filter]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq]

def outer (n K : ℕ) (h : ℝ) := ((K : ℝ) / n + 4) / h

theorem covers (hw : phaseIn b w) (hℓ : N.length b = n * h) (hn : 0 < n)
    (hh : 0 < h) (hM : 1 ≤ M) (hm : h * M ≤ 1) (hR : R ⊆ box K) :
    Covers N b w R M (outer n K h) := by
  intro a ha i hi j
  have hs : h ≤ 1 := (le_mul_of_one_le_right hh.le hM).trans hm
  have hQ : 1 ≤ outer n K h := (one_le_div hh).mpr
    (hs.trans (by linarith only [show 0 ≤ (K : ℝ) / n by positivity]))
  have hp : ‖Grid.embed a‖ ≤ K := by rw [Grid.norm_embed]; exact mem_box_norm.mp (hR ha)
  have he : ‖N.point w (b,i+j.val)‖ ≤ K + (1 + N.length b * (100*M)) := by
    let t := N.cellRecord b a (w,i)
    have hx : N.point w (b,i+j.val) =
        Grid.embed a + Grid.Net.center N.k (N.length b) t.1 t.2.1 j.val :=
      N.cellRecord_center b a w i hi j.val
    rw [hx]
    exact (norm_add_le _ _).trans (add_le_add hp
      (Grid.Net.center_bound (by linarith [N.hk]) (N.length_pos b).le hM _ _ j))
  apply (radial_position N b w hQ _).mpr
  refine (Collision.Ring.radius_le_two_norm _).trans ?_
  refine (mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans (add_le_add he (hw.zero N)))
    (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  have eq : N.length b * (100 * outer n K h) = 100 * K + 400 * n := by
    rw [hℓ, outer]
    field_simp
    ring
  rw [eq, hℓ]
  have hn' : (1:ℝ) ≤ n := by exact_mod_cast hn
  linarith only [hn', Nat.cast_nonneg (α := ℝ) K,
    mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg (α := ℝ) n),
    mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg (α := ℝ) n)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
