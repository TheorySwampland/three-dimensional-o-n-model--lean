module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior.Grid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Joint.Piece
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Footprint.Exterior.Truncate
import Mathlib.Tactic.Linarith

/-! A bounded grid localizes thermal weak readings into the compact
pieces of a fixed open enlargement. Apply this after cutting off the
remote part of an arbitrary set, then pass to the closed subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Planar.Recovery Planar.Recovery.Plane
open Planar.Recovery.Plane.Transport
open Planar.Recovery.Plane.Hole.Reduce (view radius)
open Selection.Letter.Packet.Field.Plane (zeroRecord zeroRecord_le)
open UniqueCFT.Entropy.Kosaki (lpMeas_mono)
open scoped RealInnerProductSpace

variable {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
    {b : ℕ → Band} {μ : FieldLaw 2} {π : ℕ → Ξ → SpinConfiguration 2} {G : Ξ → Field 2}
    {S : LatticeFamily} {z a : ℕ → Spacing}
    (r : Surface.Realization ρ b μ π G (fun i => Strong.Mesh.field S (fun _ => z i) (a i)))
    (hS : IsRawField S) (hQ : Reheat.Realization S b a z μ)
    (hface : Opening.Transports ρ b μ π G (fun _ => face) zeroRecord)
    {U : Ultrafilter ℕ} (hu : (U : Filter ℕ) ≤ atTop)

open Set
open Planar.Recovery.Plane.Hole.Rectangle (shift)
open Planar.Recovery.Plane.Footprint.Exterior.Grid
open Planar.Recovery.Plane.Footprint.Exterior (Width width_nonempty sites_mono cut_closure margin)
open Planar.Recovery.Plane.Footprint.Exterior.Remote (cut cut_mono)

variable (hc₀ : Guard.Corner) (hsl : Guard.Slit)

section

variable {D V : Set ℂ} (g : Cover D) {η δ : ℝ}

include hu in
omit [IsProbabilityMeasure ρ] in
theorem reading (hη : 3*g.side ≤ η) (hV : Metric.thickening η D ⊆ V)
    (hδ : 2*g.side < δ) (w : Width g) :
    (observations r U (fun i => sites (a i) (patch g w.val)) : Set _) ⊆ Opening.pieces r V δ := by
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
      Set _) ⊆ closure (Opening.pieces r V δ) := by
  let _ := width_nonempty g
  refine Footprint.Exterior.Weak.close ?_ (reading r hu g hη hV hδ)
  intro w w'
  refine ⟨min w w',observations_mono r (.of_forall fun i => sites_mono (a i)
    (patch_anti g (min_le_left w w'))),observations_mono r (.of_forall fun i =>
      sites_mono (a i) (patch_anti g (min_le_right w w')))⟩

end

include hS hQ hface hu hc₀ in
/-- Arbitrary exterior readings can be cut to bounded squares before
passing to the closure of a specified set of magnetic vectors. -/
theorem truncate (D : Set ℂ) {T : Set (Lp ℝ 2 μ.toMeasure)}
    (hT : ∀ m, (observations r U (fun i => sites (a i) (cut D m)) : Set _) ⊆ T) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ closure T := by
  let B (m i : ℕ) := sites (a i) (cut D m)
  have hm : Monotone fun m => observations r U (B m) := by
    intro j k hjk
    exact observations_mono r (.of_forall fun i => sites_mono _ (cut_mono D hjk))
  intro y hy
  apply Footprint.Exterior.Weak.close hm.directed_le hT
  refine compare r hS hQ hface hu (fun i => sites (a i) D) B
    (fun _ i => sites (a i) D) (fun _ _ hx => (mem_sites.mp hx).1)
    (fun _ _ _ hx => (mem_sites.mp hx).1) (fun _ _ => Subset.rfl) ?_ hy
  intro N hN _ _ ε hε
  obtain ⟨m,hgap⟩ := Remote.gap hc₀ hQ.fine hQ.mass D hN hε
  exact ⟨m,hgap.mono fun _ hi K hk _ => hi K hk⟩

variable {D E : Set ℂ}

include hS hQ hface hu hc₀ hsl

/-- After a finite cut, keep the same open enlargement for all mesh
diameters. For each grid only the inset width varies with the test. -/
theorem localize (hD : Bornology.IsBounded D) (hE : IsOpen E) (h : closure D ⊆ E) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ Opening.inside r E := by
  obtain ⟨V,ho,hc,hv,η,hη,hV⟩ := margin hD hE h
  intro y hy
  refine ⟨V,ho,hc,hv,fun δ hδ => ?_⟩
  obtain ⟨g,hg,hg'⟩ := exists_small hD hη hδ
  let B (w : Width g) (i : ℕ) := sites (a i) (patch g w.val)
  apply pieces_of_limits r hu g hg hV hg'
  refine compare r hS hQ hface hu (fun i => sites (a i) D) B
    (fun w i => B w i ∪ sites (a i) D) (fun _ _ hx => (mem_sites.mp hx).1)
    (fun _ _ _ hx => (mem_sites.mp hx).1) (fun _ _ => subset_union_right) ?_ hy
  intro _ _ _ hs ε hε
  obtain ⟨w,hw,hgap⟩ :=
    ((show ∀ᶠ w : ℝ in 𝓝[>] 0, w ∈ Set.Ioo 0 (g.side / 2) from
      Ioo_mem_nhdsGT (half_pos g.side_pos)).and (Grid.gap hc₀ hsl hQ.fine hQ.mass hD g hs hε)).exists
  exact ⟨⟨w,hw⟩,hgap.mono fun _ hi K _ => hi K⟩

/-- A positive open margin localizes all weak observations, including
observations on unbounded planar sets. -/
theorem buffered {e : ℝ} (he : 0 < e) (hE : IsOpen E) (h : Metric.thickening e D ⊆ E) :
    (observations r U (fun i => sites (a i) D) : Set _) ⊆ closure (Opening.inside r E) :=
  truncate r hS hQ hface hu hc₀ D fun m =>
    localize r hS hQ hface hu hc₀ hsl (Footprint.Exterior.Remote.cut_bounded D m) hE (cut_closure he h m)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Opening.Exterior
end
