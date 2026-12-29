module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Response
import Mathlib.Topology.Bases
import Mathlib.Tactic.Linarith

/-! The finitely many scalar readings and the positive part of the
mirror excess form one first-countable observation. Its ultrafilter
limit is a cluster point of the original sequence, hence a subsequential
limit of all the observations together. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin

open Critical Filter MeasureTheory NonGaussian Stress.Fixed
open Uniqueness.Rank.Radial.Wall.Read (space)
open Sample (Exterior outerWord)
open scoped Topology RealInnerProductSpace

theorem select {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν)
    {Q : FieldLaw 2} {Δ K C M u : ℝ} {a : ℕ → Spacing} {r : ℕ → ℕ}
    {U : Ultrafilter ℕ} (hU : (U : Filter ℕ) ≤ atTop)
    (X : ∀ i, Wall.Test (r i)) (S : Finset Exterior) (h : ℕ → ℕ)
    {w : space Q Δ} (hw : ‖w‖ ≤ C*M)
    (ht : ∀ v ∈ S, Tendsto (fun i => ∫ σ, (outerWord hν (a i) Δ v.val).val σ *
        (X i).val σ ∂ν.toMeasure) (U : Filter ℕ) (𝓝 ⟪pointVector Q Δ v,w⟫))
    (hm : ∀ ε > (0 : ℝ), ∀ᶠ i in (U : Filter ℕ),
        Shell.mirror ν (X i).val (h i) ≤ ‖step Q Δ (K/u) w‖ + ε) :
    ∃ (l : ℕ → ℕ) (w : space Q Δ), Tendsto l atTop atTop ∧ ‖w‖ ≤ C*M ∧
      (∀ v ∈ S, Tendsto (fun i => ∫ σ, (outerWord hν (a (l i)) Δ v.val).val σ *
          (X (l i)).val σ ∂ν.toMeasure) atTop (𝓝 ⟪pointVector Q Δ v,w⟫)) ∧
      ∀ ε > (0 : ℝ), ∀ᶠ i in atTop,
        Shell.mirror ν (X (l i)).val (h (l i)) ≤ ‖step Q Δ (K/u) w‖ + ε := by
  let read (i : ℕ) (v : S) := ∫ σ, (outerWord hν (a i) Δ v.val.val).val σ *
    (X i).val σ ∂ν.toMeasure
  let target (v : S) := ⟪pointVector Q Δ v.val,w⟫
  let D := ‖step Q Δ (K/u) w‖
  let excess (i : ℕ) := max 0 (Shell.mirror ν (X i).val (h i) - D)
  have hread : Tendsto read (U : Filter ℕ) (𝓝 target) :=
    tendsto_pi_nhds.mpr fun v => ht v.val v.property
  have hexcess : Tendsto excess (U : Filter ℕ) (𝓝 0) := by
    refine tendsto_order.mpr ⟨fun t hneg => .of_forall fun i => hneg.trans_le (le_max_left _ _),
      fun ε hε => ?_⟩
    filter_upwards [hm (ε/2) (half_pos hε)] with i hi
    change max 0 (Shell.mirror ν (X i).val (h i) - D) < ε
    exact max_lt_iff.mpr ⟨hε, by linarith only [hi,hε]⟩
  have hjoint : Tendsto (fun i => (read i, excess i)) (U : Filter ℕ) (𝓝 (target, 0)) :=
    hread.prodMk_nhds hexcess
  obtain ⟨l, hl, hs⟩ := (hjoint.mapClusterPt.mono hU).tendsto_subseq
  refine ⟨l, w, hl.tendsto_atTop, hw, fun v hv => ?_, fun ε hε => ?_⟩
  · exact tendsto_pi_nhds.mp hs.fst_nhds ⟨v,hv⟩
  · have he : Tendsto (excess ∘ l) atTop (𝓝 0) := hs.snd_nhds
    filter_upwards [he.eventually_lt_const hε] with i hi
    have hle : Shell.mirror ν (X (l i)).val (h (l i)) - D ≤ excess (l i) :=
      le_max_right _ _
    change _ ≤ D + ε
    rw [add_comm D ε]
    exact (sub_lt_iff_lt_add.mp (hle.trans_lt hi)).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin
end
