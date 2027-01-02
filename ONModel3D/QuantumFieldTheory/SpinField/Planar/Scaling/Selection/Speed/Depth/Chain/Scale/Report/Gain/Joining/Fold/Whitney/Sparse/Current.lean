module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Status
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Previous

/-! Collect the one-visit data after fixing the truncation, the moment order and the path budget. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg average)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open Magnetic.Word.Toll (evaluate)
open Magnetic.Word.Observation (scalar record Charge Budget)
open Meet.Reading (project)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s s' k : ℕ} {x x' : X}
    {M ε η α δ H : ℝ} {d N : ℕ}
open Filter Asymptotics Real Meet
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {w a A₀ : ℕ → ℝ} {N₀ : ℕ → ℕ} {D : ℕ}
    {z : ℕ → ℤ → Letters A}

set_option maxHeartbeats 1100000 in
theorem current (ha : PositiveScale l a) (hD : 1 ≤ D) (hB : 1 ≤ B)
    (hu : Trace.Source l N₀ K z U)
    (ht : Track.Long l (depth a D) N₀) (k d N : ℕ) :
    ∀ᶠ s in l, Status K (z s) U s (depth a D s) k d N B (a s)⁻¹ := by
  have hj := Observation.top ha hD
  have hc := hu.controlled l le_rfl _ hj ht
  have hd := (eventually_all_finset (range (k+1))).mpr fun r _ =>
    hc r 1 N B hB le_rfl
  have hp := Observation.prices ha hB (hu.cost le_rfl hj ht) k d
  have hf := Observation.advances ht (hu.forward l le_rfl _ hj ht) B k N
  filter_upwards [hp,hf,hu.screened _ hj ht N B hB,hd] with s hs hv hw hr
  exact ⟨hu.positive s,hu.reads s,hs,hv,hw,fun r h => hr r (mem_range_succ_iff.mpr h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
