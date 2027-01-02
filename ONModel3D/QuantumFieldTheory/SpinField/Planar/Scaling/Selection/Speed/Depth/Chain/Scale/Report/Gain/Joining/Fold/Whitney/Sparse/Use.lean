module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Path

/-! Normalize both evaluation directions by the same scalar and absorb the total path length in one spare power. -/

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
open Magnetic.Word.Observation (order)
open scoped Topology

variable [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {l : Filter ℕ} {w a A₀ : ℕ → ℝ} {N₀ : ℕ → ℕ}
    {u : ℕ → X} {R : ℝ} {D r : ℕ} {z : ℕ → ℤ → Letters A}

set_option maxHeartbeats 1300000 in
theorem use_path
    (hc : Consistent U) (h : Trace.Path K B j n i F)
    (hx : ‖x‖ ≤ α) (hy : ‖x'‖ ≤ α) (hn : n ≤ j^B)
    (ha : 0 < α) (hα : α ≤ 1/50) (hh : (k+1:ℝ)*α ≤ 1/4)
    (hl : (n+1:ℝ)*α ≤ 1) (hk : order r ≤ k) (he : Collar.base j^(order r) ≤ α^(order r))
    (v : Status K (z s) U s j k (order r) (order r) B α⁻¹)
    (v' : Status K (z s') U s' j k (order r) (order r) B α⁻¹)
    (hw : Aligned U s s' j k B x x' (α^(2*(r+3)))) :
    distance U s s' i x x' k F ≤ 6*α^r := by
  have hb := Observation.budget r hk ha hα hh he
  have hd : 1 ≤ order r := by unfold Observation.order; omega
  have hq := path hc (Observation.unit ha hx) (Observation.unit ha hy)
    (by rw [smul_inv_smul₀ ha.ne']; exact hx.trans (by linarith))
    (by rw [smul_inv_smul₀ ha.ne']; exact hy.trans (by linarith))
    hd (pow_pos ha _) hb v v' (by rw [smul_inv_smul₀ ha.ne',smul_inv_smul₀ ha.ne']; exact hw) h hn
  rw [smul_inv_smul₀ ha.ne',smul_inv_smul₀ ha.ne'] at hq
  refine hq.trans ?_
  calc
    _ = ((n+1:ℝ)*α) * (6*α^r) := by ring
    _ ≤ _ := mul_le_of_le_one_left (by positivity) hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
