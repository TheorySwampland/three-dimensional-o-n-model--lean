module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Transfers
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Budget
import Mathlib.Tactic.Positivity

/-! Price the true corrected rows starting at any level of the circuit. The cost uses the cardinality of the marked sets at each layer. -/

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

theorem Transfers.scheduled
    (h : Transfers m H (fun j => E (i+j)) (fun j => Precision.Partition.payment (d₀ (i+j))) N B P)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < N, ∀ X ∈ E (i+j), Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hk : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hm : 0 < M)
    (hc : Translation.Packet.allowance m H*K ≤ C)
    (hp : ∀ j < N, On q (E (i+j)) (d₀ (i+j)) (K * (((width m:ℝ)^M)⁻¹)^(i+j)))
    (h₀ : P 0 R x z) :
    Layer B w N (schedule C ((((width m:ℝ)^M)⁻¹)^i)) 0 R x z := by
  have hA : 0 ≤ Translation.Packet.allowance m H := mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  have hC := (mul_nonneg hA hk).trans hc
  refine h.layers hH hw hB (fun _ => by unfold schedule; positivity)
    (fun j _ X => Precision.Partition.nonneg (d₀ (i+j) X)) ?_ (Nat.zero_le _) h₀
  intro j hj y
  refine (Precision.Circuit.priced (D := E) (d := d₀) (hs j hj) hq ha hk hb hm
    (hp j hj) y).trans ?_
  unfold schedule
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

theorem Transfers.shallow
    (tr : Transfers m H E (fun j => Precision.Partition.payment (d₀ j)) h B P)
    (hc : Cluster L ℓ N A l) (hn : (names L ℓ l A).card ≤ n)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < h, ∀ X ∈ E j, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hk : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hm : 0 < M)
    (hp : ∀ j < h, On q (E j) (d₀ j) (K * (((width m:ℝ)^M)⁻¹)^j))
    (h₀ : P 0 (register A) x z₀)
    (hy : 1 ≤ y) (hr : 0 ≤ r) (ht : y*r ≤ 1)
    (hg : B ≤ 4*(cap b r n * a^χ)) (hf : 2*w*(Translation.Packet.allowance m H*K) ≤ r)
    (he : y*|z₀-z| ≤ B) : Resolved x z b r n a χ y D := by
  have hA : 0 ≤ Translation.Packet.allowance m H := mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  have hh : Transfers m H (fun j => E (0+j)) (fun j => Precision.Partition.payment (d₀ (0+j))) h B P := by
    simpa only [Nat.zero_add] using tr
  have hx := hh.scheduled hH hw hB (by simpa using hs) hq ha hk hb hm le_rfl
    (by simpa using hp) h₀
  rw [pow_zero] at hx
  exact resolved hc hn hy hr ht hB hg (mul_nonneg hA hk) zero_le_one
    (by simpa only [mul_one] using hf) hx he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
