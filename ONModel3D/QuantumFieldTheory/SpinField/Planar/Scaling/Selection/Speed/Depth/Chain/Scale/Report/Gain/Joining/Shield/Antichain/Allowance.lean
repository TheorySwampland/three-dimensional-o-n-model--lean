module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Envelope
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Shift
import Mathlib.Tactic.Positivity

/-! A correction at a vacant singleton and a real activity share a summable allowance. Use the same rate from any stopping layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop

open Finset Reference
open scoped Classical
open Shield.Zoom (Cluster)
open Physical.Ancestor (names)
open Stress.Fixed.Construction.Mesh.Root.Block (index mem_tile)
open Shield.Frontier.Letter (Register)
attribute [local instance 2000] indexDecidable stopDecidable

variable {m k j n ℓ l N : ℕ} {L : Experiment.Layout m}
    {A : Finset L.Index}

open Precision (Layer remaining schedule)
open Physical.Stationary.Measured (Resolved)
open Initial (cap)
open Real (exp)
variable {D h w : ℕ} {y r B b a χ C δ x z z₀ : ℝ}

open Turn
open Turn.Draw (Marked)
open Precision.Partition (Objects Region payment)
open Translation.Packet (capacity packets)
variable {E : ℕ → Objects} {cost : ℕ → Finset Site → ℝ} {H : ℝ}
    {P : ℕ → Register Site → ℝ → ℝ → Prop}
    {R : Register Site} {v : ℕ → ℝ}

open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Fast (On)
open Real (log)
open Translation.Packet (allowance)
variable {Q V : Finset Site → Type} [∀ X, Fintype (Q X)] [∀ X, NormedAddCommGroup (V X)]
    {d₀ : ℕ → ∀ X, Q X → V X} {q K : ℝ} {M i : ℕ}

theorem Transfers.allowance
    (h : Transfers m H (fun j => E (i+j)) (fun j => envelope m M q K (i+j)) N B P)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < N, ∀ X ∈ E (i+j), Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M) (h₀ : P 0 R x z) :
    Layer B w N (schedule (Translation.Packet.allowance m H*K)
      ((((width m:ℝ)^M)⁻¹)^i)) 0 R x z := by
  have hA : 0 ≤ Translation.Packet.allowance m H :=
    mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  refine h.layers hH hw hB (fun _ => by unfold schedule; positivity)
    (fun _ _ => envelope_nonneg hK) (fun j hj => ?_) (Nat.zero_le _) h₀
  exact envelope_priced (hs j hj) hq ha hK hb hM i j

theorem Transfers.first
    (h : Transfers m H E (envelope m M q K) N B P)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < N, ∀ X ∈ E j, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M) (h₀ : P 0 R x z) :
    Layer B w N (schedule (Translation.Packet.allowance m H*K) 1) 0 R x z := by
  have h' : Transfers m H (fun j => E (0+j)) (fun j => envelope m M q K (0+j)) N B P := by
    simpa only [Nat.zero_add] using h
  simpa only [pow_zero] using h'.allowance hH hw hB
    (by simpa only [Nat.zero_add] using hs) hq ha hK hb hM h₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
