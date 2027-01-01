module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Defect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll.Local

/-! Induct on the exact path. Every postprocessing contracts and every step or new read contributes at most one unit to the moment normalization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll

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
    {U : ℤ → Reference.Expansion ℕ A X} {s k p : ℕ} {x : X}
    {q : Letters A} {M ε : ℝ}

open Filter Real
open Magnetic.Word.Track (Long)
open Magnetic.Actual.Integrability (Whole)
variable {l : Filter ℕ} {u T₀ : ℕ → ℕ} {z : ℕ → ℤ → Letters A}
variable [Nonempty A] {v : ℤ → Letters A} {H : ℝ}

def Price (K : Channel (width m) A) (v : ℤ → Letters A)
    (U : ℤ → Reference.Expansion ℕ A X) (s j k p B : ℕ) (M : ℝ) : Prop :=
  ∀ n ≤ j^B, ∀ (i : ℤ) {S : Finset Site} {I : Type} [Fintype I] (F : Kernel (↥S → A) I),
    Trace.Path K B j n i F → ∀ x : X, ‖x‖ ≤ 1 → moment (v i) F U s i x k p ≤ M

variable [MeasurableSingletonClass A]

set_option maxHeartbeats 1200000 in
theorem prefix_bound (hp : ∀ i S y, 0 < entries (v i) S y)
    (hu : ∀ i S, Reads (entries (v i) S) U s i) (hc : Consistent U)
    (hr : ∀ i : ℤ, i.natAbs ≤ B*j → K.push (v i) = v (i+1))
    (hd : ∀ i : ℤ, i.natAbs ≤ B*j → Track.Local K (v i) U (k+1) p 0 B s j i)
    (hs : Pays K v U s j (k+1) p B)
    (h₀ : Closed v U s j (k+1) p B H)
    (h₁ : Closed v U s j (k+1) (p*2) B M)
    (h₂ : ∀ d ≤ k, Price K v U s j d (p*2) B M)
    (hM : 1 ≤ M) (hH : 1 ≤ H) (hh : factor k p * M ≤ H)
    (h : Trace.Path K B j n i F) (hn : n ≤ j^B) (hx : ‖x‖ ≤ 1) :
    moment (v i) F U s i x (k+1) p ≤ (n+1:ℝ)^p * H := by
  induction h with
  | start hb hf =>
    simpa only [Nat.cast_zero,zero_add,one_pow,one_mul] using
      h₀ _ hb.1 _ hf x hx (k+1) le_rfl
  | @post S T I J _ _ n i F G hb h prior ih =>
    rw [Nat.cast_succ]
    exact (contracts hc (hu i) (hp i) h _ _ _).trans
      ((ih (by omega)).trans (mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (by positivity) (le_add_of_nonneg_right zero_le_one) _)
        (zero_le_one.trans hH)))
  | @step S I _ n i F hb prior ih =>
    rw [Nat.cast_succ]
    refine grow (outcome_nonneg (v i) (advance K F)) (show (0:ℝ) < n+1 by positivity)
      (fun y => coeff (k+1) (density F U s (i+1) x y))
      (fun y => coeff (k+1) (density (advance K F) U s i x y)) ?_
      ((hs i F hb prior.support x hx).trans hH)
    rw [outcome_advance,hr i hb.1]
    exact ih (by omega)
  | @read S I J _ _ n h i F a ha G hb hw hf hd₀ hu₀ prior ih =>
    have he := hd i hb.1 x hx a h S hw ha F G hf
    rw [pow_zero] at he
    have hprev : n ≤ j^B := by omega
    have hall := Trace.Path.read ha G hb hw hf hd₀ hu₀ prior
    rw [Nat.cast_succ]
    exact extend hM (show (0:ℝ) < n+1 by positivity) he
      (h₁ i hb.1 _ hd₀ x hx) (h₁ i hb.1 _ hu₀ x hx)
      (fun d hd => h₂ d hd _ hprev i _ prior x hx)
      (fun d hd => h₂ d hd _ hn i _ hall x hx) hh (ih hprev)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Toll
end
