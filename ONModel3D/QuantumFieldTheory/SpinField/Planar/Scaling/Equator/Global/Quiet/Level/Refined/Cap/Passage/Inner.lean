module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Passage.Head

/-! Convergence of the complete interior form in a fixed physical chart under uniform decay. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage


open Set Metric Filter
open UniqueCFT.Entropy.PulseWord.Algebra
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open Level.Read (SlitBound slit_prepared)
open Level.Read.Mix (gain direction norm_direction)
open Refined.Cell (tile index Resolves algebra envelope wide sheets)
open Refined.Transverse (Circles Geometry pack_single)
open scoped Topology ENNReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {Ω x y : H} {X : ℕ → H} {P Q R B E L A : VonNeumannAlgebra H}
    {M : Set ℂ → VonNeumannAlgebra H} {s t C u : ℝ}

variable [TopologicalSpace.SeparableSpace H]
    {ι : Type} [DecidableEq ι] [Fintype ι] {D : ι → Set ℂ}
    {N S T V : Set ℂ} {c p : ℂ} {b d r : ℝ}
local notation "M₀" => planeNet G.net
local notation "W" => placed (planeNet G.net) s

open Refined.Dyadic (step)
open Refined.Surface (State)
open Refined.Section (charge)
open Cap.Reservoir (Schedule Sample tail)
open Cap.Window (Atoms ring)
variable {E₀ : Set ℂ} {δ i o : ℝ} {d₀ : ℕ → ℝ}

local notation "E₁" => ball c b
local notation "T₁" => ring c i o
local notation "W₀" => W (envelope u)

theorem inner (m : State G y s) (hr : Read.Dyadic.Regional G)
    (hΩ : ‖G.vacuum‖ = 1) (hy : ‖y‖ = 1) (ho : Reading.Ordinary W y G.vacuum u)
    (h : Stream B G.vacuum X x C) (ht : 0 < t)
    (j : Pair W u c b δ i o) (ha : Select.Aligned u t E₁)
    (hb : Window.Room W (envelope u) B)
    (hd : Uniform W G.vacuum X) (hx : Dyadic.Decay W x G.vacuum) :
    Tendsto (fun n => Window.innerForm W G.vacuum u (step t) c b i o (X n)) atTop
      (𝓝 (Window.innerForm W G.vacuum u (step t) c b i o x)) := by
  have hi := h.mono (((m.net.placed m.scale).planar.isotone j.room).trans hb.inside)
  have h₁ := front m.net m.circles hr m.scale c j.cuts.pos j.cuts.lower j.cuts.upper hΩ hi
  have h₂ := belt m hr hΩ hy ho h ht j ha hb hd hx
  simp only [Window.innerForm,Window.form,Window.mass_unit h.unit,Window.mass_unit (h.units _)]
  exact h₁.add h₂

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Passage
end
