module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Record
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Grid.Lattice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Weak.Directed
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Contact.Piece
import Mathlib.Tactic.Linarith

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior

open Critical Scaling Filter MeasureTheory Strong
open NonGaussian (betaChi)
open Scaling.Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open StatisticalMechanics Transport
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open Hole.Reduce (view)
open scoped Topology RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ]
    {ρ : Measure Ξ} [IsProbabilityMeasure ρ] {ν : ProbabilityMeasure (SpinConfiguration 2)}
    {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z : Spacing → Spacing} {a : ℕ → Spacing}
    (r : Realization ρ ν.toMeasure μ π G (fun n => Mesh.field S z (a n)))
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hl : Tendsto (fun n => law ν S z (a n)) atTop (𝓝 μ))
    (hn : μ.toMeasure ≠ Measure.dirac (0 : Field 2))
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

open Hole.Rectangle (shift)
open Set Grid

variable {D V : Set ℂ} (g : Cover D) {η δ : ℝ}

abbrev Width (g : Cover D) := ↥(Ioo 0 (g.side / 2))

theorem width_nonempty : Nonempty (Width g) := by
  obtain ⟨w,h⟩ := nonempty_Ioo.mpr (half_pos g.side_pos)
  exact ⟨⟨w,h⟩⟩

theorem sites_mono (a : Spacing) {D V : Set ℂ} (h : D ⊆ V) :
    sites a D ⊆ sites a V :=
  fun _ hx => mem_sites.mpr ⟨(mem_sites.mp hx).1,h (mem_sites.mp hx).2⟩

include hu in
omit [IsProbabilityMeasure ρ] in
theorem reading (hη : 3*g.side ≤ η) (hV : Metric.thickening η D ⊆ V)
    (hδ : 2*g.side < δ) (w : Width g) :
    (observations r U (fun i => sites (a i) (patch g w.val)) : Set _) ⊆ Contact.pieces r V δ := by
  let lo' := fun p : g.cells => shift (lo g.side p.val) w.val
  let hi' := fun p : g.cells => shift (hi g.side p.val) (-w.val)
  have hw := w.prop.2
  have hw' := w.prop.1
  rintro y ⟨f,C,hb,hf,hy⟩
  refine ⟨↥g.cells,inferInstance,lo',hi',?_,?_,?_,?_,?_,
    (U : Filter ℕ),inferInstance,hu,fun _ => 0,
    fun i => sites (a i) (patch g w.val),C,f,tendsto_const_nhds,?_,hb,hf,hy⟩
  · intro p
    change lower g.side p.val 0 + w.val ≤ lower g.side p.val 0 + g.side + -w.val
    linarith only [hw]
  · intro p
    change lower g.side p.val 1 + w.val ≤ lower g.side p.val 1 + g.side + -w.val
    linarith only [hw]
  · intro p q hpq
    apply Set.disjoint_left.mpr
    intro z hz hz'
    obtain ⟨d,c,hs | hs⟩ := piece_line g hw' hpq
    · exact (hs.1 z hz).not_ge (hs.2 z hz').le
    · exact (hs.1 z hz').not_ge (hs.2 z hz).le
  · exact fun p _ hz => patch_subset g hη hw'.le hV (mem_iUnion.mpr ⟨p,hz⟩)
  · intro p
    refine lt_of_le_of_lt (Metric.diam_le_of_forall_dist_le ?_ ?_) hδ
    · exact mul_nonneg zero_le_two g.side_pos.le
    · exact fun _ hx _ hy => dist_inset hw'.le hx hy
  · refine .of_forall fun i x hx => ?_
    change x ∈ sites (a i) (patch g w.val) at hx
    rw [sites_eq] at hx
    obtain ⟨z,hz,he⟩ := hx
    exact ⟨z,hz,by rw [he,dist_self]⟩

include hu in
omit [IsProbabilityMeasure ρ] in
theorem pieces_of_limits (hη : 3*g.side ≤ η) (hV : Metric.thickening η D ⊆ V)
    (hδ : 2*g.side < δ) :
    ((⨆ w : Width g, observations r U (fun i => sites (a i) (patch g w.val))).topologicalClosure :
      Set _) ⊆ closure (Contact.pieces r V δ) := by
  let _ := width_nonempty g
  refine Weak.close ?_ (reading r hu g hη hV hδ)
  intro w w'
  refine ⟨min w w',observations_mono r (.of_forall fun i => sites_mono (a i)
    (patch_anti g (min_le_left w w'))),observations_mono r (.of_forall fun i =>
      sites_mono (a i) (patch_anti g (min_le_right w w')))⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Plane.Footprint.Exterior
end
