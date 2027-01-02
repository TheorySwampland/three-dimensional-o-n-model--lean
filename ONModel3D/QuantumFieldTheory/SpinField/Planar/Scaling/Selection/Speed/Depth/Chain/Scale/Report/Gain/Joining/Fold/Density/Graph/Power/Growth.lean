module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Density.Graph.Power.Induction
import Mathlib.Tactic.Choose

/-! At each degree the shorter convolutions have a common bound, valid at every signed time and shell length. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power

set_option maxHeartbeats 1200000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 220000
set_option synthInstance.maxSize 1024

open Filter Finset Asymptotics Meet Network Selection.Path Selection.Path.Series
open Move
open Line (fee)
open scoped Topology Classical

variable {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {l : Filter ℕ} {w : ℕ → ℝ} {v : Family ℕ X X}
    {r ρ σ : ℝ}
    {J : Steps X} {a : ℤ} {j n s : ℕ}

theorem growth (hr : 0 ≤ r) (hJ : Slow l (Safe r J) J) :
    Slow l (Safe r J) (run r J) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro ρ σ hρ hσ
    have h₁ := Line.root hρ
    have h₂ := Line.root hσ
    have hI : ∀ i, i < n → Rate l (Safe r J) (run r J) i (Real.sqrt ρ) (Real.sqrt σ) :=
      fun i hi => ih i hi h₁ h₂
    have hD : ∀ i, Rate l (Safe r J) J i (Real.sqrt ρ) (Real.sqrt σ) :=
      fun i => hJ i h₁ h₂
    unfold Rate at hI hD
    choose! U hU hu hu' using hI
    choose D hD hd hd' using hD
    let G (s : ℕ) := ∑ i ∈ range n, D (i+1) s * U (n-(i+1)) s
    have hg (s : ℕ) : 0 ≤ G s := by
      refine sum_nonneg fun i hi => mul_nonneg (hd _ _) (hu _ ?_ _)
      have := mem_range.mp hi
      omega
    have hG : G =O[l] fun _ => (1:ℝ) := by
      refine IsBigO.fun_sum (A := fun i s => D (i+1) s * U (n-(i+1)) s) fun i hi => ?_
      have hlt : n-(i+1) < n := by have := mem_range.mp hi; omega
      simpa only [one_mul] using (hD (i+1)).mul (hU _ hlt)
    let c := ‖constFormalMultilinearSeries ℝ X (1:ℝ) n‖
    refine ⟨fun s => c + r/(1-σ) * G s,?_,?_,fun s hs => propagate hr hρ hσ hs (hg s) ?_⟩
    · exact (isBigO_const_const c one_ne_zero l).add (hG.const_mul_left _)
    · exact fun s => add_nonneg (norm_nonneg _) (mul_nonneg
        (div_nonneg hr (sub_pos.mpr hσ.2).le) (hg s))
    intro a j
    rw [mul_sum]
    refine sum_le_sum fun i hi => ?_
    have hlt : n-(i+1) < n := by have := mem_range.mp hi; omega
    rw [← Line.split hρ hσ a j,mul_mul_mul_comm]
    exact mul_le_mul (hd' _ s hs a j) (hu' _ hlt s hs a j)
      (mul_nonneg (fee_nonneg h₁ h₂ _ _) (norm_nonneg _)) (hd _ _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Density.Graph.Power
end
