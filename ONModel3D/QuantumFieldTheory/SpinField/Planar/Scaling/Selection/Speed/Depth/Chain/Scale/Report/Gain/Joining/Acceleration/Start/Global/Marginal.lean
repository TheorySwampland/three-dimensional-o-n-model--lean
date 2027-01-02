module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Background
import Mathlib.Tactic.Linarith

/-! Bound the increase caused by moving or appending a local set of centers. The motion bound pays for only the new centers, including when the old centers are removed. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global

open Network Network.Flow MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open Real (exp)
open scoped Classical Topology

namespace Background

open Spherical.Atlas
open Network.Volume (unitVolume)
open Set
variable {ι α β χ : Type} [Fintype ι] [Fintype α] [Fintype β] [Fintype χ]
    {p : ι → Atlas.Space} {a : ι → ℝ}
    {q : α → Atlas.Space} {b : α → ℝ}
    {x : β → Atlas.Space} {c : β → ℝ}
    {v : χ → Atlas.Space} {d : χ → ℝ}
    {D s r : ℝ}

theorem replace (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hc : ∀ i, 0 < c i) (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∃ j, p j = v i ∧ a j ≤ d i) ∨ (∃ j, x j = v i ∧ c j ≤ d i))
    (D : ℝ) : extra v d q b D - extra p a q b D ≤
      Gap.total (Sum.elim p x) (Sum.elim a c) D - Gap.total p a D := by
  refine increment ha hb hc hd (fun r z hz => ?_) D
  obtain ⟨i,hi,ht⟩ := mem_iUnion.mp hz
  rcases h i with ⟨j,he,hle⟩|⟨j,he,hle⟩
  · exact Or.inl (mem_iUnion.mpr ⟨j,hle.trans hi,he.symm ▸ ht⟩)
  exact Or.inr (mem_iUnion.mpr ⟨j,hle.trans hi,he.symm ▸ ht⟩)

theorem move (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hd : ∀ i, 0 < d i)
    (h : ∀ i, (∃ j, p j = v i ∧ a j ≤ d i) ∨ (∃ j, x j = v i ∧ c j ≤ d i))
    (i : ι) (hi : a i ≤ r)
    (hx : ∀ j, ‖x j‖ = 1) (hn : ∀ j, dist (x j) (p i) ≤ r)
    (hs : 0 < s) (hc : ∀ j, s ≤ c j) (hsr : s ≤ r) (hrD : r ≤ D) (hD : D ≤ 1) :
    extra v d q b D - extra p a q b D ≤
      Fintype.card β * (16*unitVolume) * (Real.log (r/s) + 3) := by
  have hl := replace (q := q) ha hb (fun j => hs.trans_le (hc j)) hd h D
  have hu := Gap.append ha i hi hx hn hs hc hsr hrD hD
  linarith only [hl,hu]

theorem loss (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) (D : ℝ) :
    Gap.total p a D ≤ extra p a q b D + Gap.total q b D := by
  rw [extra,sub_add_cancel]
  exact Gap.dominate (p := p) (q := Sum.elim p q) ha (positive ha hb) (fun i => ⟨Sum.inl i,rfl,le_rfl⟩) D

end Background

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global
end
