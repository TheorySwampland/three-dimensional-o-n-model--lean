module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation.Input

/-! Total variation along an actual path. The inductive error is never multiplied by the number of possible fresh or past observations. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation

open Critical Reference Finset PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Magnetic.Word.Random (Kernel)
open Magnetic.Word.Latent (add triple outcome density stage Consistent outcome_nonneg)
open Magnetic.Word.Probe (Reads)
open Magnetic.Word.Trace (Post Near Path Support advance)
open scoped Classical

variable {A I J : Type} [Fintype A] [Fintype I] [Fintype J] [MeasurableSpace A]
    {m B j n : ℕ} {K : Channel (width m) A} {S T : Finset Site} {i : ℤ}
    {F : Kernel (↥S → A) I} {G : Kernel (↥T → A) J}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {s k : ℕ} {x : X}
    {p q : Letters A} {M ε : ℝ}
open Magnetic.Word.Toll (evaluate)
open Meet.Reading (project)
variable {α : ℝ} {d : ℕ} {f g : X → Direction}
variable {η H δ : ℝ} {N : ℕ} {v z : ℤ → Letters A}

variable [MeasurableSingletonClass A] [Nonempty A]

set_option maxHeartbeats 1200000 in
theorem path (hp : ∀ i S y, 0 < entries (v i) S y)
    (hq : ∀ i S y, 0 < entries (z i) S y)
    (hu : ∀ i S, Reads (entries (z i) S) U s i) (hc : Consistent U)
    (hy : ‖α • x‖ ≤ 1)
    (hb : Budget α M δ H ε (Collar.base j^N) k d)
    (hw : Input K v z U s j k d N B x α M δ)
    (h : Trace.Path K B j n i F) (hn : n ≤ j^B) :
    tested U s i (v i) (α • x) k F ≤ (n+1:ℝ)*ε := by
  induction h with
  | start hs hf =>
    rw [Nat.cast_zero,zero_add,one_mul]
    exact (hw.initial _ hs.1 _ hf).trans hb.unit
  | @post S T I J _ _ n i F G hs hh prior ih =>
    rw [Nat.cast_succ,add_mul _ 1 ε,one_mul]
    exact (post hc hh).trans ((ih (by omega)).trans
      (le_add_of_nonneg_right (hb.margin.trans hb.unit)))
  | @step S I _ n i F hs prior ih =>
    rw [Nat.cast_succ,add_mul _ 1 ε,one_mul]
    exact (step prior.support.2 (hw.forward i hs.1) (hw.update i hs.1) F).trans
      (add_le_add (ih (by omega)) hb.shift)
  | @read S I J _ _ n h i F a hs G hS hr hf hd hn' prior ih =>
    let D := Track.report (K := K) (a := a) (h := h) hs
    have hD (y o) : 0 < D.mass y o := (K.block (a.rim h) (project hs y)).positive o
    have h₀ := positive (hq i S) hD
    have h₁ := positive (hp i S) hD
    have hm := relax (hw.target i hS.1 a h S hr hs F G hf) hb.exchange
    have ht := relax (hw.source i hS.1 a h S hr hs F G hf) hb.exchange
    have hprev : n ≤ j^B := by omega
    have hall := Trace.Path.read hs G hS hr hf hd hn' prior
    have hd' := hw.price _ hn i _ hall
    have he := bound (hu i S) hb.pos hb.small h₀ hb.mass hd'
      (hw.price 0 (Nat.zero_le _) i _ (.start hS hd))
      (hw.price 0 (Nat.zero_le _) i _ (.start hS hn'))
      (hw.price n hprev i _ prior) hb.rare hb.triangle (fun r hr' => by
        simpa only [pow_one] using hw.determinant r hr' i hS.1 _ hy a h S hr hs F G hf)
    rw [Nat.cast_succ,add_mul _ 1 ε,one_mul]
    exact (compare (hu i S) (hq i S) h₀ h₁ hb.price hb.mass hb.margin hm ht he
      (hw.initial i hS.1 _ hn') (hw.initial i hS.1 _ hd)).trans
        (add_le_add (ih hprev) hb.cost)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Observation
end
