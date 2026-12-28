module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Core
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Base
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Paired.Absolute
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Screen
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Projection.Base

/-! Uniform rough and sharp bounds on the same path of free states.
For the sharp bound the remote radius stays in the lower-leg price. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open Collision.Ring (Stack link)
open Collision.Projection (band base absolute_base unitAt)
open Collision.Probe (Ends PairBound extra charged_pos Ratio base_screen_at toll_range)
open Collision.Probe.Estimate (pairCost_pos_at tripleCost_pos_at)
open Collision.Replica.Free (Legs)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge}

theorem rough_at (Q : BudgetAt ν z Γ) (W : Peak.Windows) (k : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {R δ : ℝ} (hδ : 0 < δ), 10 ≤ R → ∀ {S : Stack},
      FitsAt Q (band W R hδ) S → ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in Γ.net, ∀ {P N : Legs},
      Ends W R c n k P N →
      PairBound W n (link (ν n) z n) (extra (ν n) z S.absolute n P N) C := by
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
        Probe.Control W n (link (ν n) z n) (extra (ν n) z (base W |t|) n P N) η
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
    have hg : 0 ≤ link (ν n) z n i j :=
      mul_nonneg (sq_nonneg _) ((Q.control.free n).twoPoint_nonneg _)
    exact (hp he he.toll_far hR (toll_range W R n) (hs he) i hi j hj).trans
      (mul_le_mul_of_nonneg_right (hratio.mul hC.le) (add_nonneg hg zero_le_one))
  · intro a ha
    exact (hl he he.toll_far (toll_range W R n) (hs he) a ha).trans (hratio.mul hL.le)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
