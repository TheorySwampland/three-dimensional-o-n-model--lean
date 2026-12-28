module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Prefix
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Tested
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Board

/-! Transfer the vacuum approximation to the signed disk and its
adjoint on every finite prefix of the physical table. -/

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

variable {ι : Type*} {l : Filter ι} {d : ι → ℕ} {S : ∀ i, Mask (d i)}
  {hd : ∀ i, 1 ≤ d i} {Y : ∀ i, Operator (S i)} {v : ℕ → ι → State}
  {u : ∀ i, Column (S i)}

/-- Only the vacuum needs to be approximated by the projected
cells. The calibration uses local matrix elements of the same cells. -/
def Panel (l : Filter ι) (hd : ∀ i, 1 ≤ d i) (u : ∀ i, Column (S i))
    (Y : ∀ i, Operator (S i)) : Prop :=
  ∀ δ > (0:ℝ), ∃ (m : ℕ) (c : ∀ i, Cells (S i) (Fin m)),
    Column.Calibrated l hd u c Y ∧ (∀ᶠ i in l, Nonnegative (c i)) ∧
    ∀ᶠ i in l, dist (actual (hd i) (c i).projection origin) origin ≤ δ

theorem Panel.approximates (hp : Panel l hd u Y) (hr : Reachable l hd Y v) :
    Approximates l hd Y v (fun i => (u i).reference (hd i)) := by
  intro n ε hε
  obtain ⟨δ,hδ,ha⟩ := hr.prefix n hε
  obtain ⟨m,c,ht,hc,hv⟩ := hp δ hδ
  refine ⟨m,c,Column.tested ht,hc,fun k hk => ?_⟩
  filter_upwards [ha k hk,hv] with i hi he
  exact hi.close he

variable {N : ι → ℕ} {a : ℝ}

/-- A concrete table from a common normalized interior column. -/
def table {S : ∀ i, Mask (size a (N i))} (hd : ∀ i, 1 ≤ size a (N i))
    (u : ∀ i, Column (S i)) (Y : ∀ i, Operator (S i)) (v : ℕ → ι → State)
    (h₀ : ∀ i, v 0 i = origin)
    (hc : ∀ k, Domination.Controls l
      (fun i => rim (S i) (hd i) ((u i).reference (hd i)))
      (fun i => rim (S i) (hd i) (v k i)))
    (hp : Panel l hd u Y) (hr : Reachable l hd Y v) : Table l N a where
  width := hd
  shell := S
  op := Y
  state := v
  ref i := (u i).reference (hd i)
  vacuum := h₀
  prepare := hc
  approx := hp.approximates hr

end Split

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
