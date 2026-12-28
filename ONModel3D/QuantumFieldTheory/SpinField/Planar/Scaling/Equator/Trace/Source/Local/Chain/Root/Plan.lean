module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Chain.Root.Cover

/-! Retain precisely one translated ordinary table at each active
root. The external marks are absent from every such table. -/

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

variable {N : Nets} {b : Bool} {w : Nets.Sample} {R : Finset Site}
    {A : Stokes.Potential} {m n K : ℕ} {x v : Fin m → Point 2} {h M Q : ℝ}

structure Frame (N : Nets) (b : Bool) (w : Nets.Sample) (A : Stokes.Potential)
    (x v : Fin m → Point 2) (n : ℕ) (h M Q : ℝ) (R : Finset Site) : Prop where
  lattice : 0 < n
  fraction : 0 < h
  length : N.length b = n * h
  depth : 1 ≤ M
  small : h * M ≤ 1 / 4
  region : Region A x v n (h * M) R
  cover : Covers N b w R M Q

theorem Frame.of_box (hw : Response.Root.phaseIn b w)
    (hn : 0 < n) (hh : 0 < h) (hℓ : N.length b = n * h) (hM : 1 ≤ M)
    (hm : h * M ≤ 1 / 4) (hg : Region A x v n (h * M) R) (hR : R ⊆ box K) :
    Frame N b w A x v n h M (outer n K h) R :=
  ⟨hn, hh, hℓ, hM, hm, hg, covers hw hℓ hn hh hM (hm.trans (by norm_num)) hR⟩

theorem anchored (N : Nets) (b : Bool) (w : Nets.Sample) (i : Site) :
    i ∈ N.single w (N.anchor w (b,i)) b :=
  (N.wide_frame w.1 b).mem_labels.mpr rfl

namespace Frame

variable (s : Frame N b w A x v n h M Q R) (ν : Grid.Law) (z : Spacing → Spacing)
    (W : Grid.Window)

include s in
theorem radius : (mesh n).val ≤ h * M := by
  rw [Response.mesh_val s.lattice]
  refine le_trans ?_ (le_mul_of_one_le_right s.fraction.le s.depth)
  have hn : (0 : ℝ) < n := by exact_mod_cast s.lattice
  apply (inv_le_iff_one_le_mul₀ hn).mpr
  rw [mul_comm, ← s.length]
  exact (by norm_num : (1 : ℝ) ≤ 4).trans (N.length_four b)

include s in
theorem idle (j : Grid.Net.Index N.k Q) (ha : N.anchor w (b,j.val) ∉ R) :
    Rigid {table N b w W ν z n h Q x with root := .inl j}
      (Stokes.motion A) (Stokes.boundary A) (h * M) := by
  obtain ⟨y, hy⟩ := s.region.inactive s.radius ha (anchored N b w j.val)
  exact rigid _ s.small (y := y) hy

include s in
theorem width : h * M ≤ 100 * (h * M) := by
  have h₀ := mul_nonneg s.fraction.le (zero_le_one.trans s.depth)
  linarith only [h₀]

def plan : Plan (table N b w W ν z n h Q x) (Stokes.motion A) (Stokes.cutLine A) (h * M)
  | .inl j =>
    if ha : N.anchor w (b,j.val) ∈ R then
      let a := N.anchor w (b,j.val)
      let hi := anchored N b w j.val
      let f := s.cover a ha j.val hi
      let hu := trim ν z W s.lattice s.fraction s.length s.depth hi f
        (s.region.separated s.radius ha hi)
      .keep (J := Grid.Net.Index N.k M) inferInstance
        (localTable ν W (Grid.heights N.k N.D) N.k n h M a (N.cellRecord b a (w,j.val)))
        (labels m f) (hu.mono s.width)
    else .flat (s.idle ν z W j ha)
  | .inr i => .flat (rigid _ s.small (y := v i) (s.region.marked i))

theorem clear (l : Fin m → Fin 2) :
    ∀ i, (s.plan ν z W i).Clear (marks (Grid.Net.Index N.k Q) l) := by
  rintro (j|i)
  · rw [plan]
    split
    · exact fun _ _ he => Sum.inl_ne_inr he
    · exact True.intro
  · exact True.intro

end Frame

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Local.Report.External
end
