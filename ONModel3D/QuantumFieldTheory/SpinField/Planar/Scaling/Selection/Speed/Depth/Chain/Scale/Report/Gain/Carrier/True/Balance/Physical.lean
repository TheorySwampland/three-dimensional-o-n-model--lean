module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Reassign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Balance.Preview
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Drive.Balance
import Mathlib.Tactic.Positivity

/-! Every physical update realizes the prescribed finite source with
uniform moment and translation estimates for an arbitrary common order. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference
open Recovery.Letter (Sensor Word)
open Tier (Route coarse duo)
open UniqueCFT.Report (Law)
open Meet.Reading (Hilbert)
open Schedule (lex)
open scoped Classical
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω}

open Recovery.Layer.Band.Tree (grouped combine)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Feedback (summed)
open Tier (Slim Glides fixed)
open Real (exp)

variable {A U : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    [Fintype U] {m k N : ℕ} {K : Channel (width m) A} {κ δ d D e E : ℝ}
    {hc : Meet.Mixing.Interior K} {B : ℕ → ℝ} {r : Route A (Word A m)}
    {J : Word A m → Law U} {b : U → A} {G : Book (Word A m) U}

omit [Nonempty A] in
theorem reported_lower {L : ℕ} {P : Sensor A 0 L} {p : Letters A} (h : Reported ν p P κ δ) :
    Lower p κ := by
  rw [← h.draw]
  exact Reference.Sensor.lower _ ν h.positive.le fun σ i a => h.floor σ i a

theorem physical (hν : IsFreeBoundaryState betaChi ν) :
    ∃ δ₀ > (0:ℝ), Spin.Drive.Physical ν δ₀ := by
  obtain ⟨δ₁,hδ₁,h₁⟩ := assign hν
  obtain ⟨δ₂,hδ₂,c,hc,C,hC,h₂⟩ := display hν
  obtain ⟨δ₃,hδ₃,h₃⟩ := control hν
  refine ⟨min δ₁ (min δ₂ δ₃),lt_min hδ₁ (lt_min hδ₂ hδ₃),?_⟩
  intro A _ _ _ _ m K hK r hr κ hκ hκ' δ _ hδ B hB k hk
  obtain ⟨e₁,e⟩ := le_min_iff.mp hδ
  obtain ⟨e₂,e₃⟩ := le_min_iff.mp e
  obtain ⟨U,_,_,_,_,J,b,G,t⟩ := tracked r
  obtain ⟨ε,hε,hεκ,hε',he⟩ := Update.suitable (ν := ν) (hc := hK) (δ := δ) (B := B) r hκ hκ'
  obtain ⟨d,hd,D,hD,ha⟩ := h₁ hK t hr ε hε hε' k hk B hB
  obtain ⟨a,ha',M,hM,hi⟩ := h₃ ε hε
  obtain ⟨L,hL,hg⟩ := t.size κ hκ
  obtain ⟨w,hw,W,hW,ht⟩ := t.switch hk ha'
    (by positivity : 0 ≤ r.length*(2*M)) hc hC.le hL
  let E := reassignedBound (min d w) D W
  refine ⟨min a (min d w/2),lt_min ha' (half_pos (lt_min hd hw)),
    max (2*M) E,lt_max_of_lt_left (by positivity),?_⟩
  intro μ s hx
  have hu := he s hx
  have hs := ha hεκ e₁ s hu
  have hb := reads_last t.channel (grouped s.P m)
  rw [hr,← s.coarsen] at hb
  have hv := h₂ s.base s.top J b s.hh e₂ hb
  obtain ⟨hf,hscr⟩ := t.preview (hi e₃) ha'.le hM.le s hu
  have ho := ht s.hh' hv hf (hg (reported_lower s.base) s.base.entries_pos) μ lex
  exact ⟨Screened.mono (hscr μ) (by positivity) (min_le_left _ _) (le_max_left _ _),
    (reassign s μ hk hd hw hs ho).mono (min_le_right _ _) (le_max_right _ _)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Balance
end
