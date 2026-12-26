module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate.Core
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base

/-! Any fitted stack admits a pair bound independent of the probe
separation. With only the first window in the stack the remote legs
pay their own radius, and the bound survives remote normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter Estimate
open Collision.Ring (Stack link factor)
open Collision.Projection (band base base_fits absolute_base unit)
open Collision.Evolution (Budget Fits)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {Δ : ℝ}

theorem rough (Q : Budget ν z Δ) (W : Peak.Windows) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R δ : ℝ} (hδ : 0 < δ), 10 ≤ R → ∀ {S : Stack},
      Fits Q (band W R hδ) S → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs},
      Ends W R c n k P N →
      PairBound W n (link ν z n) (extra ν z S.absolute n P N) C := by
  refine ⟨_, mul_pos (pairCost_pos Q.total Δ W k) (Projection.unit_pos Δ W.pos k), ?_⟩
  intro R δ hδ hr S hf
  obtain ⟨c,hc,hs⟩ := screen hf hr k
  have ht : 0 ≤ S.absolute.dose := fun i => abs_nonneg (S.dose i)
  have hV : ∀ v ∈ ({W.r} : Finset ℝ), 0 < v := by simpa using W.pos
  have hb : Ring.Range {W.r} (fun _ => W.r) := fun _ => Finset.mem_singleton_self _
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs, pair_bound (Q := Q) (S := S.absolute) hf.absolute.strong.toPlan ht hV W k]
    with n hn hp P N he
  exact hp he (fun _ _ => rfl) W.pos hb (hn he)

theorem sharp {Q : Budget ν z Δ} (W : Peak.Windows) (k : ℕ)
    (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧
      ∀ {R t : ℝ}, 10 ≤ R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, Ends W R W.r n k P N →
        Control W n (link ν z n) (extra ν z (base W |t|) n P N) η
          (C * unit Δ R k) (L * unit Δ R k) := by
  refine ⟨_, pairCost_pos Q.total Δ W k, fun η hη =>
    ⟨_, tripleCost_pos Q.total Δ W k hη, ?_⟩⟩
  intro R t hr ht
  have hR := (by norm_num : (0:ℝ) < 10).trans_le hr
  have hV : ∀ v ∈ ({W.r,R} : Finset ℝ), 0 < v := by simpa using And.intro W.pos hR
  have hf := (base_fits (Q := Q) W.pos hr hc hQ ht).absolute
  rw [absolute_base] at hf
  have ht' : 0 ≤ (base W |t|).dose := by
    rw [← absolute_base]
    exact fun i => abs_nonneg ((base W t).dose i)
  filter_upwards [base_screen W hr Δ |t| k,
    pair_bound (Q := Q) (S := base W |t|) hf.strong.toPlan ht' hV W k,
    triple_bound (Q := Q) (S := base W |t|) hf.strong.toPlan ht' hV W k hη]
    with n hs hp hl P N he
  exact ⟨hp he he.toll_far hR (toll_range W R n) (hs he),
    hl he he.toll_far (toll_range W R n) (hs he)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
