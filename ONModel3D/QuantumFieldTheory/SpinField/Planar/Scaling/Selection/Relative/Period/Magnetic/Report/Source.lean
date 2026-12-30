module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Report.Step
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Stage

/-! Supply the local operator from a calibrated magnetic table.
Every positive-depth color in the channel then uses the same
replacement as in the external pairing identity. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report

open Network Network.Flow
open Flow.Slot (Mass)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Packing (Grid)
open Finset
open scoped Classical

variable {κ A Θ : Type} [Fintype A] [Fintype Θ] {F : Frame κ} {u Δ σ : ℝ} {m : ℕ}
local notation "X" => Table.Map F.Tone
local notation "W" => Mass F u
local notation "Y" => (A → W)
open Flow.Slot (Room SpectralWindow factor)
open Letter.Period.Magnetic.Germ (sample)

variable [Fintype κ] [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    {η : Wide} {o : F.Tables}
    (h : Room F u η (F.ratio.val^(Δ+2*σ))) (p : Flow.Slot.Placement F u)
    (v : SpectralWindow o η Δ (F.ratio.val^(Δ+2*σ))) (k : ℕ)

def source : Replacement F u Δ σ where
  base := F.slice o η.width
  factor := factor o η
  first := h.first p o k
  leg := h.phi p o
  residual := h.residual p o
  initial := v.gauge.initial
  analytic_factor := v.gauge.analytic
  analytic_first := h.first_analytic p o v.gauge v.unit k
  analytic_leg := h.phi_analytic p o v.gauge
  analytic_residual := h.residual_analytic p o v.unit
  decay := by
    obtain ⟨ρ,C,hρ,hC,hb⟩ := Flow.Slot.common h p v k
    have hd := (hb _ (Metric.mem_ball_self hρ)).2.2.2
    exact ⟨C,hC,fun n => (hd n).2⟩

variable {S : Step F u Δ σ m A Θ}

theorem Step.source_color (he : S.op = source h p v k) {n : ℕ} (hn : n ≠ 0)
    (j : Fin 2) (x : X) (U : Y) :
    S.combined x U n (.inl j) = h.replacement p o k n j x (colors S.mark U) := by
  rw [S.combined_color x U hn,he]
  rfl

theorem Step.source_scalar (he : S.op = source h p v k) (x : X) (U : Y) :
    S.scalar x U = h.first p o k x (colors S.mark U) := by
  rw [Step.scalar,he]
  rfl

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {D : ι → MvPowerSeries ι ℝ} {M : ℕ}
    {x : (ι → ℝ) → Table.Map F.Tone} {U : (ι → ℝ) → A → Mass F u}
    {O : (ι → ℝ) → Mass F u →L[ℝ] ℝ} {j : Fin 2} {w : ℕ → Separated.Quotient D M}

theorem Step.source_sample (he : S.op = source h p v k) {n : ℕ} (hn : n ≠ 0)
    (ha : AnalyticAt ℝ x 0) (hx : x 0 = F.slice o η.width)
    (hu : AnalyticAt ℝ U 0) (ho : AnalyticAt ℝ O 0)
    (hr : h.Reads p o k D M x (fun z => colors S.mark (U z)) O j w) :
    ((F.ratio.val^(Δ+2*σ))⁻¹)^n • w n =
      sample D M (fun z => O z (S.combined (x z) (U z) n (.inl j))) := by
  simp_rw [S.source_color h p v k he hn]
  exact h.replace_reading v ha hx
    (((colors S.mark : Y →L[ℝ] Fin 2 → W).analyticAt _).comp hu) ho hr n

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Report
end
