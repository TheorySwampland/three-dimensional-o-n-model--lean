module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Estimate.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base

/-! Any fitted stack admits a pair bound independent of the probe
separation. With only the first window in the stack the remote legs
pay their own radius, and the bound survives remote normalization. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe

open Filter Estimate
open Collision.Ring (Stack link factor)
open Collision.Projection (band base base_fits_at absolute_base unit unitAt)
open Collision.Evolution (Budget BudgetAt Fits FitsAt)
open Replica.Free (Legs)

variable {ν : State} {z : UnitFn} {Γ : Ring.Gauge} {Δ : ℝ}

theorem rough_at (Q : BudgetAt ν z Γ) (W : Peak.Windows) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R δ : ℝ} (hδ : 0 < δ), 10 ≤ R → ∀ {S : Stack},
      FitsAt Q (band W R hδ) S → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs},
      Ends W R c n k P N →
      PairBound W n (link ν z n) (extra ν z S.absolute n P N) C := by
  refine ⟨_, mul_pos (pairCost_pos_at Q.total Γ W k) (charged_pos Γ W.pos k), ?_⟩
  intro R δ hδ hr S hf
  obtain ⟨c,hc,hs⟩ := screen_at hf hr k
  have ht : 0 ≤ S.absolute.dose := fun i => abs_nonneg (S.dose i)
  have hV : ∀ v ∈ ({W.r} : Finset ℝ), 0 < v := by simpa using W.pos
  have hb : Ring.Range {W.r} (fun _ => W.r) := fun _ => Finset.mem_singleton_self _
  refine ⟨c, hc, ?_⟩
  filter_upwards [hs.filter_mono Γ.late,
    pair_bound_at (Q := Q) (S := S.absolute) hf.absolute.strong.toPlanAt ht hV W k]
    with n hn hp P N he
  exact hp he (fun _ _ => rfl) W.pos hb (hn he)

theorem sharp_at {Q : BudgetAt ν z Γ} (W : Peak.Windows) (k : ℕ)
    (hc : Γ.rate W.r ≤ Q.C) (hQ : 1 ≤ Q.T) {H : ℝ} (hH : 0 < H) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧
      ∀ {R t : ℝ}, 10 ≤ R → Ratio Γ k H R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs}, Ends W R W.r n k P N →
        Control W n (link ν z n) (extra ν z (base W |t|) n P N) η
          (C * unitAt Γ R k) (L * unitAt Γ R k) := by
  have hC := pairCost_pos_at Q.total Γ W k
  refine ⟨_, mul_pos hC hH, fun η hη => ?_⟩
  have hL := tripleCost_pos_at Q.total Γ W k hη
  refine ⟨_, mul_pos hL hH, ?_⟩
  intro R t hr hratio ht
  have hR := (by norm_num : (0:ℝ) < 10).trans_le hr
  have hV : ∀ v ∈ ({W.r,R} : Finset ℝ), 0 < v := by simpa using And.intro W.pos hR
  have hf := (base_fits_at (Q := Q) W.pos hr hc hQ ht).absolute
  rw [absolute_base] at hf
  have ht' : 0 ≤ (base W |t|).dose := by
    rw [← absolute_base]
    exact fun i => abs_nonneg ((base W t).dose i)
  filter_upwards [(base_screen_at W hr Γ |t| k).filter_mono Γ.late,
    pair_bound_at (Q := Q) (S := base W |t|) hf.strong.toPlanAt ht' hV W k,
    triple_bound_at (Q := Q) (S := base W |t|) hf.strong.toPlanAt ht' hV W k hη]
    with n hs hp hl P N he
  constructor
  · intro i hi j hj
    have hg : 0 ≤ link ν z n i j :=
      mul_nonneg (sq_nonneg _) (NonGaussian.Threshold.twoPoint_nonneg Q.control.free _)
    exact (hp he he.toll_far hR (toll_range W R n) (hs he) i hi j hj).trans
      (mul_le_mul_of_nonneg_right (hratio.mul hC.le) (add_nonneg hg zero_le_one))
  · intro a ha
    exact (hl he he.toll_far (toll_range W R n) (hs he) a ha).trans (hratio.mul hL.le)

theorem rough (Q : Budget ν z Δ) (W : Peak.Windows) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R δ : ℝ} (hδ : 0 < δ), 10 ≤ R → ∀ {S : Stack},
      Fits Q (band W R hδ) S → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs},
      Ends W R c n k P N →
      PairBound W n (link ν z n) (extra ν z S.absolute n P N) C := by
  obtain ⟨C,hC,hb⟩ := rough_at Q.general W k
  exact ⟨C,hC,fun {_ _} hδ hr {_} hf => hb hδ hr hf.general⟩

theorem sharp {Q : Budget ν z Δ} (W : Peak.Windows) (k : ℕ)
    (hc : factor Δ W.r ≤ Q.C) (hQ : 1 ≤ Q.T) :
    ∃ C : ℝ, 0 < C ∧ ∀ η : ℝ, 0 < η → ∃ L : ℝ, 0 < L ∧
      ∀ {R t : ℝ}, 10 ≤ R → Q.M * |t| ≤ 1/16 →
      ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, Ends W R W.r n k P N →
        Control W n (link ν z n) (extra ν z (base W |t|) n P N) η
          (C * unit Δ R k) (L * unit Δ R k) := by
  obtain ⟨C,hC,hb⟩ := sharp_at (Q := Q.general) W k hc hQ zero_lt_one
  refine ⟨C,hC,fun η hη => ?_⟩
  obtain ⟨L,hL,hl⟩ := hb η hη
  exact ⟨L,hL,fun {R t} hr ht => hl hr (ratio_power Δ k R) ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe
