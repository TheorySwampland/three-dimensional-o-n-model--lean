module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Antichain.Margin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fix the envelope before entering the parameter neighborhood. The same envelope pays the history estimate and the cylinder allowance. -/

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
open Real (log)
open Translation.Packet (allowance)
variable {q K : ℝ} {M : ℕ} {G : ℕ → Finset Site → ℝ → ℝ → Prop}

open Filter
open scoped Topology

theorem envelope_budget (m : ℕ) (H : ℝ) (w : ℕ) (d : ℝ)
    (hr : 0 < r) (hC : 0 < C) :
    ∃ K > (0:ℝ), Translation.Packet.allowance m H * K ≤ C ∧ 2*w*(Translation.Packet.allowance m H*K) ≤ r ∧
      ∀ᶠ t : ℝ in 𝓝 0, d * |t| ≤ K := by
  have hA : 0 ≤ Translation.Packet.allowance m H :=
    mul_nonneg (Nat.cast_nonneg _) (Precision.Count.fee_pos H 2).le
  let p := 2*(w:ℝ) * Translation.Packet.allowance m H
  have hp : 0 ≤ p := by unfold p; positivity
  let Q := Translation.Packet.allowance m H + p + 1
  have hQ : 0 < Q := by unfold Q; positivity
  let K := min r C / Q
  have hk : 0 < K := div_pos (lt_min hr hC) hQ
  have he : Q*K = min r C := mul_div_cancel₀ _ hQ.ne'
  refine ⟨K,hk,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right
      (show Translation.Packet.allowance m H ≤ Q by unfold Q; linarith only [hp]) hk.le).trans
        (he.trans_le (min_le_right _ _))
  · rw [← mul_assoc]
    exact (mul_le_mul_of_nonneg_right
      (show p ≤ Q by unfold Q; linarith only [hA]) hk.le).trans
        (he.trans_le (min_le_left _ _))
  have ht := (tendsto_id (α := ℝ) (x := 𝓝 0)).abs.const_mul d
  simp only [id_eq,abs_zero,mul_zero] at ht
  exact ht.eventually_le_const hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw.Stop
end
