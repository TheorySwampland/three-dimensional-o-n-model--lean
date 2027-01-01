module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Signal.Mass
import Mathlib.Tactic.Linarith

/-! Extend the fitted primitive to all tiles of an enclosing chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest


open Set Metric Filter
open Refined.Cell (tile index Resolves algebra envelope wide sheets Fine)
open Refined.Refinement (Ignores live mem_live live_algebra)
open Refined.Surface (State)
open Refined.Transverse (Circles)
open UniqueCFT.Modular (Cyclic)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Wedge (Motion conjugate)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (FiniteInfo Apart anti)
open Cap.Window (Fixture Measurement ring read middle front innerForm)
open Cap.Reservoir (Charts)
open Refined.Dyadic (step)
open scoped Topology InnerProductSpace

variable {ι : Type} [DecidableEq ι] [Fintype ι]
    {E T V : Set ℂ} {D : ι → Set ℂ}
    {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H}
    {x y z Ω : H} {B : VonNeumannAlgebra H} {U : Motion H}
    {f l : Finset (Finset ι) → ℝ}
    {K : Submodule ℂ H} {q κ a b s t C δ i o δ' i' o' : ℝ} {c : ℂ}

variable [TopologicalSpace.SeparableSpace H] {u : Cyclic B Ω} {v : Cyclic B.commutant Ω}

theorem mesh (m : Partition M y Ω κ a D l) (g : Read.Dyadic.Detects M Ω)
    (hl : ∀ p ∈ envelope κ, M (ball p (2*(a/8))) ≤ B) (hi : M (envelope κ) ≤ B)
    (hx : ‖x‖ = 1) (hp : Quarter.Pairs u v x z 1) :
    ∃ f, Parity.Tested (algebra M (envelope κ) D) x Ω (wide κ a D) f := by
  let V := envelope κ
  have he : Resolves V D V := ⟨m.chart.open_base,Subset.rfl,fun _ => .inl fun _ hy => hy.1⟩
  obtain ⟨f,hf,hw⟩ := Match.make m.chart m.tested.base (Circles.ball 0 (Cell.chart_pos m.ratio))
    m.circles he (by linarith only [m.step] : 0 < a/8) m.small_tiles g hl hi hx hp
  have hs : index V D V = live V D := by
    ext S
    rw [Cell.mem_index,mem_live]
    exact ⟨fun h => h.mono inter_subset_left,fun ⟨x,h⟩ => ⟨x,h,h.1⟩⟩
  rw [hs] at hf hw
  have hm := live_algebra M V D
  refine ⟨f,m.tested.base,hx,?_⟩
  intro N A L h
  have hh : Valuation.Cut (wide κ a D) (· ⊆ live V D) (N ∩ live V D)
      (A ∩ live V D) (L ∩ live V D) := by
    refine ⟨?_,h.left.mono Finset.inter_subset_left Finset.inter_subset_left,
      h.right.mono Finset.inter_subset_left Finset.inter_subset_left,fun _ ha _ hb =>
        h.apart _ (Finset.mem_inter.mp ha).1 _ (Finset.mem_inter.mp hb).1⟩
    rw [← Finset.union_inter_distrib_right,← Finset.union_inter_distrib_right]
    exact Finset.inter_subset_right
  have ht := (hf.reads hh).2
  rw [hm.observed,hm.observed] at ht
  exact ⟨hf.restored hm hw ⟨Finset.inter_subset_right,h.left,h.right,h.apart⟩,ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Quest
end
