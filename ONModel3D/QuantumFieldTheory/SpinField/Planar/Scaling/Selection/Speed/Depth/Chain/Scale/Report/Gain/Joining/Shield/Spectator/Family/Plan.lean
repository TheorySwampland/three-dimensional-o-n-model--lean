module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family.Series

/-! Collapse the finitely many concrete contact keys to one price without restricting the set of physical directions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family

open Filter
open scoped Classical Topology NNReal ENNReal

variable {V B E F G : Type}
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]
    [NormedAddCommGroup G] [NormedSpace ℝ G]
    {δ : V → B} {f : V → ℝ → E} {g : V → ℝ → F}

open Network Network.Flow
open Acceleration.Start
open Acceleration.Start.Transfer

open Acceleration.Start.Contact (Key)
variable {κ : Type} {Φ : Frame κ} {n : ℕ}

theorem plan {u : V → Key Φ n → ℝ → Table.Map (Contact.Index n)}
    (h : ∀ j, Across δ (fun i => u i j)) (hd : ∀ i, ‖δ i‖ ≤ 1) :
    ∃ K ≥ (1:ℝ), ∀ i, Nonempty (Contact.Plan Φ (u i) K 0) := by
  choose M hM hs using fun j => (h j).vector hd
  let K := 1 + ∑ j, M j
  have hp (j) : 0 ≤ M j := zero_le_one.trans (hM j)
  have h₁ : 1 ≤ K := le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => hp j)
  have h₂ (j) : M j ≤ K :=
    (Finset.single_le_sum (f := M) (fun k _ => hp k) (Finset.mem_univ j)).trans
      (le_add_of_nonneg_left zero_le_one)
  refine ⟨K,h₁,fun i => ?_⟩
  choose s h₀ hu using fun j => hs j i
  let e := fun j => Classical.choice (hu j)
  exact ⟨⟨h₁,s,fun j => by rw [norm_zero]; exact h₀ j,
    fun j => ⟨(e j).z,fun k => ((e j).bound k).trans
      (pow_le_pow_left₀ (hp j) (h₂ j) _),(e j).sum⟩⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Spectator.Family
end
