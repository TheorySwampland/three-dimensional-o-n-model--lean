module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Head
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Stabilizer.Swap.Limit

/-! The central inversion turns the inside form into the outside form. Independence from the auxiliary disks allows the symmetric pair to be used once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap

open Set Metric Filter
open Refined.Cell (tile anchor anchor_mem envelope Resolves index sheets wide)
open Refined.Valuation (edge)
open Refined.Refinement (Length restrict ignores_restrict mem_live)
open Refined.Section (Axis)
open Refined.Reading (axisCenter)
open Refined.Congruence (LevelIndex Scene Priced original straight_rule drawnAt straight Drawn)
open Refined.Transverse (Circles)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Cap.Window (ring Fixture middle)
open scoped Classical Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {c : ℂ} {s a m b R u t C r i o δ η : ℝ} {σ : Bool}
    {K : Finset (ℂ × ℝ)}

local notation "T" => ring c i o
local notation "E" => ball c b
local notation "P" => placed (planeNet G.net) t

open UniqueCFT.Geometry.Wedge (Motion)
open Refined.Congruence (normalized spaced prices)
open Refined.Dyadic (step)

variable {U : Motion H} {η' d : ℝ}



open Loop.Time
open Cap.Window (innerForm outerForm)
variable [TopologicalSpace.SeparableSpace H]

theorem outer (h : Scene G x t u) (g : Pair P u c b δ i o)
    (hd : d ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u d E) :
    outerForm P G.vacuum u (step d) c b i o x =
      other (P E) x G.vacuum (Surface.one P x G.vacuum u (step d) E) := by
  obtain ⟨K,hK,hk⟩ := ha
  have ht := zero_lt_one.trans hd.1
  have hl := Window.readings h.state h.vacuum h.unit h.ordinary g (Dyadic.tends ht)
    (Dyadic.budget h.decay ht h.ratio hK hk)
  rw [Window.outerForm,Window.form,Window.mass_unit h.unit]
  exact hl.2.symm

theorem symmetric_form (h : Scene G x t u) (h' : Scene G (U x) t u)
    (q : Actor (planeNet G.net) G.vacuum U (t • c) (t*b))
    (g : Pair P u c b δ i o) (hn : Narrow b i o) (hd : d ∈ Ioo (1:ℝ) 2)
    (ha : Select.Aligned u d E) :
    outerForm P G.vacuum u (step d) c b i o (U x) =
      innerForm P G.vacuum u (step d) c b i o x := by
  have hv := equal h h' (actor h.state.scale q) g hn hd ha
  have hw := head q h.state.net h.state.circles h.state.scale hn h.unit h.vacuum
  rw [outerForm,innerForm,Window.form,Window.form,Window.mass_unit h'.unit,
    Window.mass_unit h.unit,hv]
  exact congrArg (· + Window.edge P (U x) G.vacuum u (step d) E T) hw

theorem change {τ : ℕ → ℝ} {V : Filter Light.Index}
    (q : Lower.Source G τ V) (hf : Cell.Dilates G) (h : Scene G x t u)
    (h' : Scene G (U x) t u) (hv : Actor (planeNet G.net) G.vacuum U (t • c) (t*b))
    (g : Pair P u c b δ i o) (hd : d ∈ Ioo (1:ℝ) 2) (ha : Select.Aligned u d E) :
    outerForm P G.vacuum u (step d) c b i o (U x) =
      innerForm P G.vacuum u (step d) c b i o x := by
  obtain ⟨i',o',δ',hn,g'⟩ := choose q hf h.state.scale g.target
  rw [outer h' g hd ha,one h g hd ha,← outer h' g' hd ha,← one h g' hd ha]
  exact symmetric_form h h' hv g' hn hd ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Stabilizer.Swap
end
