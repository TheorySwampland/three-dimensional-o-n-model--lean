module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Entry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Functional
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Calibrate

/-! Ordinary cell insertions preserving the physical subspace on
both legs already give the weighted tests for the signed compression. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Split

open Cross.Plane (State)
open Positive.Cross (Frame)
open Selection.Threshold (Fiber)
open Disk.Cone (Member Acts)
open ContinuousLinearMap (adjoint)

variable {ι : Type*} {J : Type} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {Y : ∀ i, Operator (S i)}
  {c : ∀ i, Cells (S i) J} {u : ∀ i, Column (S i)} {P : Fiber}
  {l : Filter ι} {F : Frame P l}

structure Reduces (F : Frame P l) (hd : ∀ i, 1 ≤ d i) (u : ∀ i, Column (S i))
    (c : ∀ i, Cells (S i) J) : Prop where
  forward : ∀ j : J, Carries F (fun i x => (u i).insert (c i) (hd i) j x)
  back : ∀ j : J, Carries F (fun i x => adjoint ((u i).insert (c i) (hd i) j) x)

theorem Reduces.first (hr : Reduces F hd u c) (j : J) :
    Stable F S hd (fun i x => (u i).insert (c i) (hd i) j x) :=
  stable (Y := fun i => (u i).place (c i) j) (hr.forward j)

theorem Reduces.second (hr : Reduces F hd u c) (j : J) :
    Stable F S hd (fun i x => adjoint ((u i).insert (c i) (hd i) j) x) := by
  have hb := hr.back j
  simp only [Column.insert,← actual_dual] at hb ⊢
  exact stable hb

variable [CompleteSpace P.E] {A : P.E →L[ℝ] P.E} {L : Ultrafilter ι}
  {C : Frame P (L : Filter ι)}

theorem Reduces.visible (hr : Reduces C hd u c)
    (hv : Member C (fun i => (u i).reference (hd i)))
    (ha : Acts C (fun i => actual (hd i) (Y i)) A) :
    Visible C hd u c Y := by
  have ht : Stable C S hd (fun i x => actual (hd i) (Y i) x) := by
    refine stable fun v hm => ?_
    obtain ⟨x,hx⟩ := hm
    exact ⟨_,ha.forward _ _ hx⟩
  constructor
  · intro j
    have hc := hr.forward j _ hv
    simp only [Column.insert_reference] at hc
    exact hc
  intro a f hf _ hb
  refine ((hr.second a.1).comp (ht.comp (hr.first a.2))).functional (hr.first a.1) hv
    (a := fun i p => Column.entry (c i) (Y i) a p.2) ?_ ?_ hf ?_
  · exact fun i => (u i).compression (c i) (hd i) (Y i) a
  · exact fun i p => Column.entry_le (c i) (Y i) a p.2
  exact fun i => (u i).weighted_multiple (c i) (hd i) (Y i) a f hf hb

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
