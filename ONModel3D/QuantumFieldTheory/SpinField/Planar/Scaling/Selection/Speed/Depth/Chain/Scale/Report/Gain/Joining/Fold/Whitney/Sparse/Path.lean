module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Sparse.Read

/-! A single path carries both signed expansions. Only the length of the path appears in the final error. -/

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
variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {z z' : ℤ → Letters A}

set_option maxHeartbeats 2200000 in
theorem path (hc : Consistent U)
    (hx : ‖x‖ ≤ 1) (hx' : ‖x'‖ ≤ 1)
    (hy : ‖α • x‖ ≤ 1) (hy' : ‖α • x'‖ ≤ 1)
    (hd : 1 ≤ d) (hδ : 0 < δ) (hb : Budget α M δ H ε (Collar.base j^N) k d)
    (v : Status K z U s j k d N B M) (v' : Status K z' U s' j k d N B M)
    (hw : Aligned U s s' j k B (α • x) (α • x') δ)
    (h : Trace.Path K B j n i F) (hn : n ≤ j^B) :
    distance U s s' i (α • x) (α • x') k F ≤ (n+1:ℝ)*(6*ε) := by
  have hε := small hb
  induction h with
  | start hs hf =>
    rw [Nat.cast_zero,zero_add,one_mul]
    exact (hw _ _ hs hf).trans (hb.unit.trans (by linarith))
  | @post S T I J _ _ n i F G hs hh prior ih =>
    rw [Nat.cast_succ,add_mul _ 1 (6*ε),one_mul]
    exact (process hc hh).trans ((ih (by omega)).trans
      (le_add_of_nonneg_right (by positivity)))
  | @step S I _ n i F hs prior ih =>
    rw [Nat.cast_succ,add_mul _ 1 (6*ε),one_mul]
    exact (both prior.support.2 (v.forward i hs.1 _ hy) (v'.forward i hs.1 _ hy') F).trans
      (add_le_add (ih (by omega)) (by linarith only [hb.shift,hε]))
  | @read S I J _ _ n h i F a hs G hS hr hf hd₀ hn' prior ih =>
    let D := Track.report (K := K) (a := a) (h := h) hs
    have hD (y o) : 0 < D.mass y o := (K.block (a.rim h) (project hs y)).positive o
    have h₀ := Observation.positive (v.positive i S) hD
    have h₁ := Observation.positive (v'.positive i S) hD
    have hm := Observation.relax (v.source i hS.1 a h S hr hs F G hf) hb.exchange
    have hm' := Observation.relax (v'.source i hS.1 a h S hr hs F G hf) hb.exchange
    have hq := v.bound hb hx hy hS hr hf hd₀ hn' h₀ prior hn
    have hq' := v'.bound hb hx' hy' hS hr hf hd₀ hn' h₁ prior hn
    rw [Nat.cast_succ,add_mul _ 1 (6*ε),one_mul]
    exact (append (v.reads i S) (v.positive i S) (v'.reads i S) (v'.positive i S)
      h₀ h₁ hd hδ hb hm hm' hq hq' (v.price 0 (Nat.zero_le _) i _ (.start hS hn') x hx)
      (hw _ _ hS hn')).trans (add_le_add (ih (by omega)) le_rfl)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Transfer
end
