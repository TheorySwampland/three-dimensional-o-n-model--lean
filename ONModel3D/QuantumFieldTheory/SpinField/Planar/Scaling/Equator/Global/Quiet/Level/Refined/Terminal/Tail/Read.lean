module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Terminal.Bridge.Value

/-! Use a common value on all aligned grids, including auxiliary regions absent from the measurement list. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail

open Set Metric Filter Real MeasureTheory
open Refined.Surface (State Sample)
open Refined.Cell (envelope)
open Refined.Reading (Ordinary)
open Refined.Dyadic (step)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open scoped Topology Classical

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {M : Set ℂ → VonNeumannAlgebra H} {x Ω : H}
    {F E W : Set ℂ} {κ a b s C R γ t D B h : ℝ}
    {n j k : ℕ} {p : ℂ}

local notation "P" => placed (planeNet G.net) s

structure Ready (G : Ground H) (x : H) (s κ : ℝ) : Prop where
  state : State G x s
  vacuum : ‖G.vacuum‖ = 1
  unit : ‖x‖ = 1
  ratio : κ ∈ Ioo (1:ℝ) 2
  ordinary : Ordinary (placed (planeNet G.net) s) x G.vacuum κ
  decays : Dyadic.Decay (placed (planeNet G.net) s) x G.vacuum

def Reads (G : Ground H) (x : H) (s κ : ℝ) (E : Set ℂ) (y : ℝ) :=
  ∀ᵐ u : ℝ, u ∈ Ioo (1:ℝ) 2 → ∀ f, Surface.Sequence (placed (planeNet G.net) s)
    x G.vacuum κ (step u) E f → Tendsto f atTop (𝓝 y)

def read (G : Ground H) (x : H) (s κ : ℝ) (E : Set ℂ) :=
  if h : ∃ y, Reads G x s κ E y then h.choose else 0

variable [TopologicalSpace.SeparableSpace H]

theorem Ready.reads (h : Ready G x s κ) (w : Cap.Window κ E) :
    Reads G x s κ E (read G x s κ E) := by
  obtain ⟨v,hv,f⟩ := Dyadic.initial (Transverse.Circles.ball 0 (Cell.chart_pos h.ratio))
    (countable_singleton E) (fun _ he => by rw [mem_singleton_iff.mp he]; exact w.circles)
  have hh : ∃ y, Reads G x s κ E y :=
    ⟨_,Bridge.generic h.state h.vacuum h.ratio h.unit h.ordinary h.decays w hv (f _ rfl)⟩
  rw [read,dite_eq_left hh]
  exact hh.choose_spec

theorem Ready.eq (h : Ready G x s κ) (w : Cap.Window κ E)
    (ht : t ∈ Ioo (1:ℝ) 2) (he : Cap.Select.Aligned κ t E) :
    read G x s κ E = Surface.one P x G.vacuum κ (step t) E := by
  have hy := Bridge.generic h.state h.vacuum h.ratio h.unit h.ordinary h.decays w ht he
  by_contra hn
  have hz : volume (Ioo (1:ℝ) 2) = 0 := by
    apply measure_mono_null _ (ae_iff.mp ((h.reads w).and hy))
    intro u hu
    rintro ⟨ha,hb⟩
    obtain ⟨f,hf⟩ := Cap.sequence h.state h.vacuum h.ratio h.unit h.ordinary w
      (Dyadic.tends (zero_lt_one.trans hu.1))
    exact hn (tendsto_nhds_unique (ha hu f hf) (hb hu f hf))
  rw [Real.volume_Ioo] at hz
  norm_num at hz

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Terminal.Tail
end
