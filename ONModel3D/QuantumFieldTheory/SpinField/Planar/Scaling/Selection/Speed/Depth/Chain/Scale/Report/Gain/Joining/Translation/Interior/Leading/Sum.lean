module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading.Scalar
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Normalize.Reference

/-! At first order the only possible discrepancy after summing over the trial volume is the change of the empty-support reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading

open Finset Filter Metric
open scoped Classical Topology

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {x : ℕ → E} {C H s t : ℝ} {m : ℕ}

set_option maxHeartbeats 800000

open Reversal (evaluate)
open Reversal.Normalize (total)

variable {l : Filter ℝ} {U : Finset Site}
    {G : ℂ → Finset Site → ℂ} {A : ℝ → Finset Site → ℂ}
    {d : ℂ} {P : ℂ → ℂ}

theorem sum_difference
    (hP : ∀ᶠ t : ℝ in l, P t = evaluate (t:ℂ) (A t) U)
    (he : Tendsto (fun t : ℝ => (A t ∅ - G t ∅)/t) l (𝓝 d))
    (hn : ∀ X ⊆ U, X.Nonempty →
      Tendsto (fun t : ℝ => ((t:ℂ)^X.card * A t X - G t X)/t) l (𝓝 0)) :
    Tendsto (fun t : ℝ => (P t - total U G t)/t) l (𝓝 d) := by
  let D := fun X : Finset Site => if X = ∅ then d else 0
  have h₁ (X : Finset Site) (hX : X ∈ U.powerset) :
      Tendsto (fun t : ℝ => ((t:ℂ)^X.card * A t X - G t X)/t) l (𝓝 (D X)) := by
    rcases eq_empty_or_nonempty X with rfl|hx
    · simpa [D] using he
    simpa only [D,ite_eq_right hx.ne_empty] using hn X (mem_powerset.mp hX) hx
  have h₂ := tendsto_finsetSum U.powerset h₁
  have h₃ : ∑ X ∈ U.powerset, D X = d := by simp [D]
  rw [h₃] at h₂
  refine h₂.congr' ?_
  filter_upwards [hP] with t ht
  simp only [ht,evaluate,total,smul_eq_mul,← sum_sub_distrib,sum_div]

theorem total_first [l.NeBot] (hl : l ≤ 𝓝[≠] 0)
    (hP : ∀ᶠ t : ℝ in l, P t = evaluate (t:ℂ) (A t) U)
    (hG : Reversal.Local 0 U G) (hp : AnalyticAt ℂ P 0) (h₀ : P 0 = total U G 0)
    (he : Tendsto (fun t : ℝ => (A t ∅ - G t ∅)/t) l (𝓝 d))
    (hn : ∀ X ⊆ U, X.Nonempty →
      Tendsto (fun t : ℝ => ((t:ℂ)^X.card * A t X - G t X)/t) l (𝓝 0)) :
    coeff P 1 - coeff (total U G) 1 = d :=
  difference hl hp (Reversal.Normalize.total_regular hG) h₀ (sum_difference hP he hn)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Leading
end
