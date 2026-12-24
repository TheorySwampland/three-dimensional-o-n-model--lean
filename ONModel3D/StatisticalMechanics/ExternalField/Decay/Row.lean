module

public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Rotation

/-! Weighted row sums of the free two-point function. The bounded readings in
the local rotation identity are replaced by the two-point function itself. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay

open MeasureTheory LeeYang
open LayerBridge.Capacity (current continuous_current mean_add mean_const_mul abs_mean_le)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a e : Fin N}
  {u v : E → I} {J : E → ℝ} {w A : I → Fin N → ℝ} {f : I → ℝ}

/-- Expectation of a finite combination of two families of readings. -/
theorem mean_combine {K : Type} [Fintype K] {H : (I → Spin N) → ℝ} (hH : Continuous H)
    (c d : K → ℝ) (F G : K → (I → Spin N) → ℝ) (hF : ∀ k, Continuous (F k))
    (hG : ∀ k, Continuous (G k)) :
    mean H (fun σ => ∑ k, (c k * F k σ + d k * G k σ)) =
      ∑ k, (c k * mean H (F k) + d k * mean H (G k)) := by
  have hc (k : K) : Continuous fun σ => c k * F k σ + d k * G k σ :=
    (continuous_const.mul (hF k)).add (continuous_const.mul (hG k))
  have hi (k : K) : Integrable (fun σ => (c k * F k σ + d k * G k σ) * Real.exp (H σ))
      (prior I N) := ((hc k).mul hH.rexp).integrable_of_hasCompactSupport (.of_compactSpace _)
  have hs : mean H (fun σ => ∑ k, (c k * F k σ + d k * G k σ)) =
      ∑ k, mean H (fun σ => c k * F k σ + d k * G k σ) := by
    simp only [mean, Finset.sum_mul, ← Finset.sum_div]
    rw [integral_finsetSum _ fun k _ => hi k]
  rw [hs]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [mean_add H (F := fun σ => c k * F k σ) (G := fun σ => d k * G k σ)
    (continuous_const.mul (hF k)) (continuous_const.mul (hG k)) hH, mean_const_mul, mean_const_mul]

/-- A bounded component read together with two free components. -/
def triple (a e : Fin N) (u v : E → I) (J : E → ℝ) (w A : I → Fin N → ℝ) (i l m : I) : ℝ :=
  mean (graphAction u v J w A) fun σ => (σ i).val e * ((σ l).val a * (σ m).val a)

theorem mean_torque (m : I) :
    mean (graphAction u v J w A) (fun σ => (σ m).val a * torque a e w A f σ) =
      ∑ i, f i * (w i e * pair a u v J w A i m - 2 * A i e * triple a e u v J w A i i m) := by
  have hp (i : I) : Continuous fun σ : I → Spin N => (σ i).val a * (σ m).val a :=
    (continuous_coord i a).mul (continuous_coord m a)
  have he (σ : I → Spin N) : (σ m).val a * torque a e w A f σ =
      ∑ i, (f i * w i e * ((σ i).val a * (σ m).val a) +
        -(f i * (2 * A i e)) * ((σ i).val e * ((σ i).val a * (σ m).val a))) := by
    rw [torque, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  simp only [he]
  refine (mean_combine (continuous_graphAction u v J w A) (fun i => f i * w i e)
    (fun i => -(f i * (2 * A i e))) (fun i σ => (σ i).val a * (σ m).val a)
    (fun i σ => (σ i).val e * ((σ i).val a * (σ m).val a)) hp
    (fun i => (continuous_coord i e).mul (hp i))).trans ?_
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold pair triple
  ring

theorem mean_current (hae : a ≠ e) (m : I) :
    mean (graphAction u v J w A) (fun σ => (σ m).val a * -current u v J a e f σ) =
      -∑ b, J b * (f (u b) - f (v b)) *
        (triple a e u v J w A (u b) (v b) m - triple a e u v J w A (v b) (u b) m) := by
  have hq (i l : I) : Continuous fun σ : I → Spin N =>
      (σ i).val e * ((σ l).val a * (σ m).val a) :=
    (continuous_coord i e).mul ((continuous_coord l a).mul (continuous_coord m a))
  let c (b : E) := J b * (f (u b) - f (v b))
  have he (σ : I → Spin N) : (σ m).val a * -current u v J a e f σ =
      ∑ b, (-c b * ((σ (u b)).val e * ((σ (v b)).val a * (σ m).val a)) +
        c b * ((σ (v b)).val e * ((σ (u b)).val a * (σ m).val a))) := by
    rw [current_eq hae, ← Finset.sum_neg_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun b _ => by simp only [c]; ring
  simp only [he]
  refine (mean_combine (continuous_graphAction u v J w A) (fun b => -c b) c
    (fun b σ => (σ (u b)).val e * ((σ (v b)).val a * (σ m).val a))
    (fun b σ => (σ (v b)).val e * ((σ (u b)).val a * (σ m).val a))
    (fun b => hq _ _) (fun b => hq _ _)).trans ?_
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun b _ => ?_
  unfold triple
  ring

/-- The row estimate for a nonnegative site weight. -/
theorem row_le (hae : a ≠ e) (hJ : ∀ b, 0 ≤ J b) (hw : ∀ i, w i a = 0)
    (hA : ∀ i j, 0 ≤ A i j) (ha : ∀ i, A i a = 0) (hf : ∀ i, 0 ≤ f i) (m : I) :
    ∑ i, f i * ((w i e - 2 * A i e) * pair a u v J w A i m) ≤
      f m + ∑ b, J b * |f (u b) - f (v b)| *
        (pair a u v J w A (u b) m + pair a u v J w A (v b) m) := by
  classical
  have hH := continuous_graphAction (N := N) u v J w A
  have ht (i l : I) : |triple a e u v J w A i l m| ≤ pair a u v J w A l m :=
    abs_triple_le hJ hw ha hae i l m
  have hd := ward (f := f) (u := u) (v := v) (J := J) hae hw ha m
  simp only [mul_add] at hd
  rw [mean_add _ (F := fun σ => (σ m).val a * -current u v J a e f σ)
    (G := fun σ => (σ m).val a * torque a e w A f σ)
    ((continuous_coord m a).mul (continuous_current u v J a e f).neg)
    ((continuous_coord m a).mul continuous_torque) hH, mean_torque, mean_current hae] at hd
  have hm : f m * mean (graphAction u v J w A) (fun σ => (σ m).val e) ≤ f m :=
    (mul_le_mul_of_nonneg_left (abs_le.mp (abs_mean_le hH (continuous_coord m e)
      (abs_coord_le m e))).2 (hf m)).trans_eq (mul_one _)
  have h₁ : ∑ i, f i * ((w i e - 2 * A i e) * pair a u v J w A i m) ≤
      ∑ i, f i * (w i e * pair a u v J w A i m - 2 * A i e * triple a e u v J w A i i m) := by
    refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (hf i)
    have := mul_le_mul_of_nonneg_left (abs_le.mp (ht i i)).2
      (mul_nonneg zero_le_two (hA i e))
    linarith
  have h₂ : ∑ b, J b * (f (u b) - f (v b)) *
        (triple a e u v J w A (u b) (v b) m - triple a e u v J w A (v b) (u b) m) ≤
      ∑ b, J b * |f (u b) - f (v b)| *
        (pair a u v J w A (u b) m + pair a u v J w A (v b) m) := by
    refine Finset.sum_le_sum fun b _ => ?_
    rw [mul_assoc, mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (hJ b)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine mul_le_mul_of_nonneg_left ((abs_sub _ _).trans ?_) (abs_nonneg _)
    linarith [ht (u b) (v b), ht (v b) (u b)]
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay
end
