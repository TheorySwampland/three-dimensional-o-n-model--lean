module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Resume
import Mathlib.Tactic.Positivity

/-! Keep the geometric gain from every generation before a single-height observation. The cost paid after the restart depends on the number of sites in the observation and on its true height. -/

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

open Translation.Packet (seedRegister)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
variable {G : ℕ → Finset Site → ℝ → ℝ → Prop} {V : Finset Site} {i : ℕ}

open Real (log)
variable {q K : ℝ} {M : ℕ}

theorem Carried.tail (h : Carried A H E (envelope m M q K) N B G)
    (hH : 0 ≤ H) (hw : capacity H ≤ w) (hB : 0 ≤ B)
    (hs : ∀ j < N, ∀ X ∈ E j, Precision.Count.Connected H X)
    (hq : 0 < q) (ha : Precision.Count.constant H * exp (2-log (q^2)) ≤ 1/2)
    (hK : 0 ≤ K) (hb : 2 ≤ (width m:ℝ)) (hM : 0 < M)
    (hc : Translation.Packet.allowance m H*K ≤ C) (hi : i ≤ N)
    (he : ∀ j, j ≠ i → sites A j = ∅) (h₀ : G 0 ∅ x z) :
    Layer B w (N-i) (schedule C ((((width m:ℝ)^M)⁻¹)^i)) 0 (primary A i) x z := by
  have hA : 0 ≤ Translation.Packet.allowance m H :=
    mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  have hC := (mul_nonneg hA hK).trans hc
  have hv (j : ℕ) : 0 ≤ schedule C ((((width m:ℝ)^M)⁻¹)^i) j := by unfold schedule; positivity
  rcases h.delay h₀ hi (fun j hj => he j hj.ne) with ⟨hx,rfl⟩|hn
  · exact halt hH hw hv (Nat.zero_le _) hx
  refine (h.after hi).layers hH hw hB hv (fun _ _ => envelope_nonneg hK)
    ?_ (Nat.zero_le _) (primary_start (fun j hj => he j hj.ne') hn)
  intro j hj y
  refine (envelope_priced (hs (i+j) (by omega)) hq ha hK hb hM i j y).trans ?_
  unfold schedule
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hc (by positivity)) (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
