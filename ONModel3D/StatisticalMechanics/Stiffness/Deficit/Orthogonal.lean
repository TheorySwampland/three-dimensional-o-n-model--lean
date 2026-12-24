module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Swap
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Turn
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Mean

/-! The curvature of a plane through the axis of the field exceeds that of an
orthogonal plane at most by the magnetization times the square of the total
weight of the table. This is the contribution of the open strands,
uniform-phase-diagram/ordering/deficit.md, equation (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (contact wedge cost flow curvature)
open Slab (act continuous_act mean_double)
open LayerBridge.Capacity (turn_other mean_mono mean_sub mean_add abs_mean_le)
open ExternalField.Decay (continuous_coord abs_coord_le mean_combine)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {i j k : Fin N} {u v : E → I} {J : E → ℝ}
  {h : I → ℝ} {m : ℝ}


/-- The difference of the axes `i` and `k` in a pair of spins, times a pair of coordinates `j`. -/
def exchangePair (i j k : Fin N) (x y a b : I) (σ : I → Spin N) : ℝ :=
  ((σ x).val i * (σ y).val i - (σ x).val k * (σ y).val k) * ((σ a).val j * (σ b).val j)

omit [Fintype I] in
theorem continuous_exchangePair (x y a b : I) :
    Continuous (exchangePair (N := N) i j k x y a b) :=
  (((continuous_coord x i).mul (continuous_coord y i)).sub
    ((continuous_coord x k).mul (continuous_coord y k))).mul
      ((continuous_coord a j).mul (continuous_coord b j))

omit [Fintype I] in
theorem isBlind_pair (hij : i ≠ j) (hjk : j ≠ k) (a b : I) :
    IsBlind i k fun σ : I → Spin N => (σ a).val j * (σ b).val j where
  cont := (continuous_coord a j).mul (continuous_coord b j)
  fixed t σ := by simp only [turn_other hjk hij.symm]
  sign ε σ := by simp only [FixedCenter.Large.Sign.flip_other ε σ _ hjk]

theorem abs_mean_exchangePair_le (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hm : ∀ x, mean (act i u v J h) (fun σ : I → Spin N => (σ x).val i) ≤ m)
    (x y a b : I) : |mean (act i u v J h) (exchangePair i j k x y a b)| ≤ m := by
  refine (abs_mean_exchange_le hik hJ hh (isBlind_pair hij hjk a b) (G := 1) (fun σ => ?_) x y).trans
    ((one_mul _).trans_le (hm y))
  rw [abs_mul]
  exact (mul_le_mul (abs_coord_le a j σ) (abs_coord_le b j σ) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul 1)

omit [Fintype I] [Fintype E] in
theorem wedge_mul_sub (e f : E) (σ : I → Spin N) :
    wedge i j (σ (u e)) (σ (v e)) * wedge i j (σ (u f)) (σ (v f)) -
        wedge j k (σ (u e)) (σ (v e)) * wedge j k (σ (u f)) (σ (v f)) =
      (exchangePair i j k (u e) (u f) (v e) (v f) σ - exchangePair i j k (u e) (v f) (v e) (u f) σ) +
        (exchangePair i j k (v e) (v f) (u e) (u f) σ - exchangePair i j k (v e) (u f) (u e) (v f) σ) := by
  simp only [wedge, exchangePair]
  ring

theorem abs_mean_wedge_sub_le (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hm : ∀ x, mean (act i u v J h) (fun σ : I → Spin N => (σ x).val i) ≤ m)
    (e f : E) : |mean (act i u v J h) (fun σ : I → Spin N =>
      wedge i j (σ (u e)) (σ (v e)) * wedge i j (σ (u f)) (σ (v f)) -
        wedge j k (σ (u e)) (σ (v e)) * wedge j k (σ (u f)) (σ (v f)))| ≤ 4 * m := by
  have hH := continuous_act (N := N) i u v J h
  have hc := continuous_exchangePair (N := N) (I := I) (i := i) (j := j) (k := k)
  have hb := abs_mean_exchangePair_le hij hik hjk hJ hh hm
  have hd (x y a b x' y' a' b' : I) : Continuous fun σ : I → Spin N =>
      exchangePair i j k x y a b σ - exchangePair i j k x' y' a' b' σ :=
    (hc x y a b).sub (hc x' y' a' b')
  simp only [wedge_mul_sub]
  rw [mean_add _ (hd _ _ _ _ _ _ _ _) (hd _ _ _ _ _ _ _ _) hH,
    mean_sub _ (hc _ _ _ _) (hc _ _ _ _) hH, mean_sub _ (hc _ _ _ _) (hc _ _ _ _) hH]
  refine (abs_add_le _ _).trans ((add_le_add (abs_sub _ _) (abs_sub _ _)).trans ?_)
  linarith only [hb (u e) (u f) (v e) (v f), hb (u e) (v f) (v e) (u f), hb (v e) (v f) (u e) (u f),
    hb (v e) (u f) (u e) (v f)]

/-- The contact terms of the two planes. -/
theorem mean_cost_sub_le (hik : i ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hm : ∀ x, mean (act i u v J h) (fun σ : I → Spin N => (σ x).val i) ≤ m)
    (α : E → ℝ) : mean (act i u v J h) (cost (N := N) u v J i j α) -
      mean (act i u v J h) (cost u v J j k α) ≤ m * ∑ e, J e * (α e)^2 := by
  have hH := continuous_act (N := N) i u v J h
  have hc (p q : Fin N) (e : E) : Continuous fun σ : I → Spin N =>
      contact p q (σ (u e)) (σ (v e)) :=
    ((continuous_coord _ p).mul (continuous_coord _ p)).add
      ((continuous_coord _ q).mul (continuous_coord _ q))
  have hz (p q : Fin N) : mean (act i u v J h) (cost u v J p q α) =
      ∑ e, J e * (α e)^2 * mean (act i u v J h) fun σ => contact p q (σ (u e)) (σ (v e)) := by
    have h1 := mean_combine hH (fun e => J e * (α e)^2) (fun _ => 0)
      (fun e σ => contact p q (σ (u e)) (σ (v e))) (fun e σ => contact p q (σ (u e)) (σ (v e)))
      (hc p q) (hc p q)
    simp only [zero_mul, add_zero] at h1
    exact h1
  rw [hz, hz, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_le_sum fun e _ => ?_
  rw [← mul_sub, ← mean_sub _ (hc i j e) (hc j k e) hH, mul_comm m]
  refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hJ e) (sq_nonneg _))
  have hb := abs_mean_exchange_le hik hJ hh (u := u) (v := v) (g := fun _ => 1)
    ⟨continuous_const, fun _ _ => rfl, fun _ _ => rfl⟩ (G := 1) (fun _ => abs_one.le) (u e) (v e)
  have he : (fun σ : I → Spin N => contact i j (σ (u e)) (σ (v e)) - contact j k (σ (u e)) (σ (v e))) =
      fun σ => ((σ (u e)).val i * (σ (v e)).val i - (σ (u e)).val k * (σ (v e)).val k) * 1 := by
    funext σ
    simp only [contact]
    ring
  rw [he]
  exact (le_abs_self _).trans (hb.trans ((one_mul _).trans_le (hm (v e))))

/-- The two curvatures differ by the magnetization times the square of the table. -/
theorem curvature_le_orthogonal (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ x, 0 ≤ h x) (hm : ∀ x, mean (act i u v J h) (fun σ : I → Spin N => (σ x).val i) ≤ m)
    (α : E → ℝ) : curvature u v J i j (act (N := N) i u v J h) α ≤
      curvature u v J j k (act i u v J h) α +
        m * (∑ e, J e * (α e)^2 + 4 * (∑ e, J e * |α e|)^2) := by
  have hH := continuous_act (N := N) i u v J h
  have hw (p q : Fin N) (e : E) : Continuous fun σ : I → Spin N =>
      wedge p q (σ (u e)) (σ (v e)) :=
    ((continuous_coord _ p).mul (continuous_coord _ q)).sub
      ((continuous_coord _ q).mul (continuous_coord _ p))
  have hww (p q : Fin N) (e f : E) : Continuous fun σ : I → Spin N =>
      wedge p q (σ (u e)) (σ (v e)) * wedge p q (σ (u f)) (σ (v f)) := (hw p q e).mul (hw p q f)
  have hf (p q : Fin N) : mean (act i u v J h) (fun σ : I → Spin N => (flow u v J p q α σ)^2) =
      ∑ e, ∑ f, J e * α e * (J f * α f) * mean (act i u v J h) fun σ =>
        wedge p q (σ (u e)) (σ (v e)) * wedge p q (σ (u f)) (σ (v f)) := by
    refine Eq.trans (congrArg _ (funext fun σ => ?_)) (mean_double hH (hww p q)
      fun e f => J e * α e * (J f * α f))
    rw [flow, sq, Finset.sum_mul_sum]
    exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun f _ => by ring
  have h1 := mean_cost_sub_le (j := j) hik hJ hh hm α
  have h2 : mean (act i u v J h) (fun σ : I → Spin N => (flow u v J j k α σ)^2) -
      mean (act i u v J h) (fun σ : I → Spin N => (flow u v J i j α σ)^2) ≤
        m * (4 * (∑ e, J e * |α e|)^2) := by
    rw [hf, hf, ← Finset.sum_sub_distrib]
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine (Finset.sum_le_sum fun e _ => Finset.sum_le_sum fun f _ => ?_).trans_eq
      (b := ∑ e, ∑ f, J e * |α e| * (J f * |α f|) * (4 * m)) ?_
    · rw [← mean_sub _ (hww j k e f) (hww i j e f) hH]
      refine (le_abs_self _).trans ?_
      rw [abs_mul, abs_mul, abs_mul, abs_mul, abs_of_nonneg (hJ e), abs_of_nonneg (hJ f)]
      refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (mul_nonneg (hJ e) (abs_nonneg _))
        (mul_nonneg (hJ f) (abs_nonneg _)))
      have hb := abs_mean_wedge_sub_le hij hik hjk hJ hh hm e f
      rw [mean_sub _ (hww i j e f) (hww j k e f) hH, abs_sub_comm] at hb
      rwa [mean_sub _ (hww j k e f) (hww i j e f) hH]
    · rw [sq, Finset.sum_mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun f _ => by ring
  unfold curvature
  linarith only [h1, h2]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
