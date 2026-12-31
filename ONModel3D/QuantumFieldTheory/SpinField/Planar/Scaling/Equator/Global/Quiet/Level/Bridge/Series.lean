module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Bridge.Step
import Mathlib.Tactic.Linarith

/-! The two chosen curvatures pay the entire terminal strip by
a common summable sequence of local bills. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge

open Set Real Filter Biarc Wing
open Pivot.Tent (arm)
open Refined.Cell (Seam)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra
open scoped ENNReal Topology

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {G : Ground H} {ξ : ℝ → H}
    {f : Frame} {N U Z : Set ℂ} {a b R l t C T : ℝ} {v : ℕ → ℝ}

local notation "𝓜" => planeNet G.net

theorem Tail.price (h : Tail f a b R l N U Z) (s : Setting G ξ T C)
    (hn : IsOpen N) (ho : IsOpen U)
    (hs : Seam 𝓜 (frontier N)) (hs' : Seam 𝓜 (frontier U))
    (hp : ∀ n, t ∈ Icc (10^16*scale (-l) n) arm ∧
      Amount (ξ T) 𝓜 t (scale (-l) n) C a (v n) ∧ Amount (ξ T) 𝓜 t (scale (-l) n) C b (v n)) :
    chargeAt (ξ T) (𝓜 (atCut f N U (-l))) (𝓜 U) (𝓜 Z) ≤ Wing.cost v := by
  obtain ⟨_,_,⟨q⟩⟩ := s.source
  have hx := neg_neg_of_pos h.size.1
  let A := fun n => atCut f N U (cutoff (-l) n)
  have ha : Monotone A := (stage_mono f f 0 N U).comp (cutoff_mono hx)
  have he : ⋃ n, A n = U := by
    exact (stage_union (k := f) (j := f) (y := 0) (N := N) (U := U)
      (fun n => (cutoff_negative hx n).le)
      (fun z hz => ((cutoff_tendsto (-l)).eventually (lt_mem_nhds hz)).exists)).trans h.finish
  have hz := q.planar.locality h.apart
  refine Pivot.open_charge ⟨q.planar,q.circles⟩ s.vacuum.unit ha
    (fun _ => stage_open hn ho _ _ _ _) he (stage_subset h.mono) hz ?_
  intro n
  have hi : 𝓜 (atCut f N U (-l)) = 𝓜 (A 0) := by simp only [A,cutoff_zero]
  rw [hi]
  have hu : Apart (𝓜 (A n)) (𝓜 Z) :=
    hz.mono (q.planar.isotone (stage_subset h.mono)) le_rfl
  refine (Tip.partition (P := fun i => 𝓜 (A i)) (n := n) s.vacuum hu
    (fun i _ => q.planar.isotone (ha (Nat.le_succ i)))).trans ?_
  refine (Finset.sum_le_sum (g := fun i => ENNReal.ofReal (9*v i)) ?_).trans (sum_le_tsum _)
  intro i _
  have h₁ : cutoff (-l) i ∈ Ico (-l) 0 :=
    ⟨by simpa only [cutoff_zero] using cutoff_mono hx (Nat.zero_le i),cutoff_negative hx i⟩
  exact h.step s hn ho hs hs' h₁ ⟨cutoff_mono hx (Nat.le_succ i),cutoff_short hx i⟩
    (hp i).1 (hp i).2.1 (hp i).2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Bridge
end
