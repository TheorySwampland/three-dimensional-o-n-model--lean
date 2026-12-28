module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Slot
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Panel

/-! Reduce the lattice collar requirements to realization of the
cell vectors, vacuum approximation, and an exterior cyclic family.
Physical positivity supplies each scalar test limit. -/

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

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Mixing (PositivePlane)
open Cross.Plane (State)
open Disk.Cone (Member Acts)

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {Y : ∀ i, Operator (S i)} {u : ∀ i, Column (S i)}
  {J : Type} {c : ∀ i, Cells (S i) J} {P : Fiber} {χ : P.Charge}
  {F : Frame P l} {A : P.E →L[ℝ] P.E}

/-- The unweighted columns and bounded continuous functions of a
single entry on a column have physical representatives. -/
structure Visible (F : Frame P l) (hd : ∀ i, 1 ≤ d i) (u : ∀ i, Column (S i))
    (c : ∀ i, Cells (S i) J) (Y : ∀ i, Operator (S i)) : Prop where
  column : ∀ j : J, Member F (fun i => actual (hd i) ((u i).place (c i) j) origin)
  weight : ∀ a : J × J, ∀ f : ℝ → ℝ, ∀ hf : Continuous f, (∀ t, 0 ≤ f t) →
    ∀ hb : ∀ t, |t| ≤ 1 → ‖f t‖ ≤ 1,
    Member F (fun i => actual (hd i) ((u i).weighted (c i) (Y i) a f hf hb) origin)

variable [CompleteSpace P.E]

theorem Visible.calibrated [l.NeBot] (hv : Visible F hd u c Y)
    (hu : ∀ᶠ i in l, (u i).Nonneg) (hc : ∀ᶠ i in l, Nonnegative (c i))
    (ha : Acts F (fun i => actual (hd i) (Y i)) A)
    (hp : PositivePlane F) (ho : Mixing.Order P χ) : Column.Calibrated l hd u c Y := by
  intro a f hf hn hb
  refine ha.transfer hp ho (hv.weight a f hf hn hb) (hv.column a.2) ?_ ?_
  · filter_upwards [hu,hc] with i hi hj
    exact (Column.weighted_positive hi hj (Y i) a f hf hn hb).apply (hd i) light_origin
  filter_upwards [hu,hc] with i hi hj
  exact (Column.place_positive hi hj a.2).apply (hd i) light_origin

theorem reachable {v : ℕ → ι → State}
    (ha : Acts F (fun i => actual (hd i) (Y i)) A)
    (hr : ∀ w, Member F w → Remote l hd w)
    (hv : ∀ k, Member F (v k)) : Reachable l hd Y v := by
  intro k
  obtain ⟨x,hx⟩ := hv k
  exact ⟨hr _ (hv k),hr _ ⟨_,ha.forward _ _ hx⟩,hr _ ⟨_,ha.back _ _ hx⟩⟩

def Refines (F : Frame P l) (hd : ∀ i, 1 ≤ d i) (u : ∀ i, Column (S i))
    (Y : ∀ i, Operator (S i)) : Prop :=
  ∀ δ > (0:ℝ), ∃ (m : ℕ) (c : ∀ i, Cells (S i) (Fin m)),
    Visible F hd u c Y ∧ (∀ᶠ i in l, Nonnegative (c i)) ∧
    ∀ᶠ i in l, dist (actual (hd i) (c i).projection origin) origin ≤ δ

theorem Refines.panel [l.NeBot] (hr : Refines F hd u Y)
    (hu : ∀ᶠ i in l, (u i).Nonneg) (ha : Acts F (fun i => actual (hd i) (Y i)) A)
    (hp : PositivePlane F) (ho : Mixing.Order P χ) : Panel l hd u Y := by
  intro δ hδ
  obtain ⟨m,c,hv,hc,he⟩ := hr δ hδ
  exact ⟨m,c,hv.calibrated hu hc ha hp ho,hc,he⟩

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
