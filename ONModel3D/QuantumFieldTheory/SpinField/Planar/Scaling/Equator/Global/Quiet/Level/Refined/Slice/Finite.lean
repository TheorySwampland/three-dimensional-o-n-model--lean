module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Slice.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Sample
import Mathlib.Tactic.Linarith

/-! Measure both changes on one mesh and subtract the relative entropy on each of its four regions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice

open Set Metric Filter MeasureTheory
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.PulseWord.Algebra
open Loop.Ratio (radius)
open Latitude (widths belt)

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {A B E F : Set ℂ} {κ a s : ℝ} {v : ℕ → ℝ}

open Refined.Cell (Resolves index algebra envelope)
open Refined.Reading (Mesh Inside ClosedPair value)
open Refined.Surface (State Sample Sequence)
open Refined.Valuation (observed four)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable [TopologicalSpace.SeparableSpace H]

def Measured (M : Set ℂ → VonNeumannAlgebra H) (x Ω : H) (A B : Set ℂ)
    (u : Set ℂ → ℝ) : Prop :=
  arm M x A B ≠ ⊤ ∧ arm M Ω A B ≠ ⊤ ∧
    Bow.defect (fun E => u E - Corner.Mix.reading (M E) x Ω) A B =
      (arm M x A B).toReal - (arm M Ω A B).toReal

theorem measured {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ι → Set ℂ} {g : Finset (Finset ι) → ℝ} (m : Mesh M x Ω κ a D g)
    (d : Resolves (envelope κ) D E) (e : Resolves (envelope κ) D F)
    (hc : ClosedPair M (envelope κ) E F) (hi : Inside M (envelope κ) x Ω (E ∪ F))
    (hg : Cell.gap E F (16*a)) :
    Measured M x Ω E F (Reading.value M x Ω κ a D g) := by
  have c := m.chart
  have t := m.tested
  have hd := Cell.far m.ratio m.step m.fine (e.sdiff d) (d.sdiff e)
    (fun z hz w hw => (hg w hw z hz).trans_eq (dist_comm ..))
  obtain ⟨h₁,h₂,h₃⟩ := Reading.join_indices d e
  have hu : Disjoint (E ∩ F) (F \ closure E) :=
    disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz.1)
  have hv : Disjoint (E ∩ F) (E \ closure F) :=
    disjoint_left.mpr fun _ hz hz' => hz'.2 (subset_closure hz.2)
  have ha : Disjoint (F \ closure E) (E \ closure F) :=
    disjoint_left.mpr fun _ hz hz' => hz.2 (subset_closure hz'.1)
  have hu' := Cell.index_disjoint (e.sdiff d) hu
  have hv' := Cell.index_disjoint (d.sdiff e) hv
  have hf := (t.reads ⟨trivial,hu',hv',fun i hi j hj => (hd i hi j hj).1⟩).2
  have he := t.cross hu' hv' (Cell.index_disjoint (d.sdiff e) ha)
    ((d.inter e).exact c hc.common) (by rw [h₁]; exact e.exact c hc.right)
    (by rw [h₂]; exact d.exact c hc.left) (by rw [h₃]; exact (d.union e).exact c hc.whole)
    (by rw [h₃]; exact hi.indexed c (d.union e)) hd
  have ho (y : H) :
      observed (algebra M (envelope κ) D) y (index (envelope κ) D (E ∩ F))
        (index (envelope κ) D (F \ closure E)) (index (envelope κ) D (E \ closure F)) =
      arm M y E F := by
    rw [observed,h₂,d.algebra_eq c,(d.inter e).algebra_eq c,(e.sdiff d).algebra_eq c,arm]
  rw [ho,ho] at hf
  rw [Parity.Represents,Parity.changeAt,ho,ho,four,four,h₃,h₁,h₂] at he
  simp only [Parity.cost,d.algebra_eq c,e.algebra_eq c,(d.inter e).algebra_eq c,
    (d.union e).algebra_eq c] at he
  refine ⟨hf.1,hf.2,?_⟩
  dsimp only [Bow.defect,Reading.value,Reading.onRegion]
  linarith only [he]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Slice
