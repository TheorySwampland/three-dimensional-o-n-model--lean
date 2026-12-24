module

public import ONModel3D.StatisticalMechanics.ExternalField.Decay.Sign

/-! Domination of every covariance off the free component by the two-point
function of that component, for two arbitrary sites and components. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay

open MeasureTheory LeeYang

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a j k : Fin N}
  {u v : E → I} {J : E → ℝ} {w A : I → Fin N → ℝ}

theorem abs_covariance_le {H : (I → Spin N) → ℝ} (h : Admits a H) (haj : a ≠ j) (hak : a ≠ k)
    (l m : I) : |covariance H (fun σ => (σ l).val j) (fun σ => (σ m).val k)| ≤
      covariance H (fun σ => (σ l).val a) (fun σ => (σ m).val a) := by
  have hn (i : I) (r : I) : 0 ≤ (Pi.single i 1 : I → ℝ) r := by
    rw [Pi.single_apply]
    exact ite_nonneg zero_le_one le_rfl
  have hc (t : ℝ) (ht : |t| ≤ 1) :
      covariance H (fun σ => t * (σ l).val j) (fun σ => (σ m).val k) ≤
        covariance H (fun σ => (σ l).val a) (fun σ => (σ m).val a) := by
    refine h.compare (causal_beam (hn l) haj ht)
      (causal_beam (hn m) hak (show |(1:ℝ)| ≤ 1 by simp))
      ((continuous_coord l j).const_mul _) (continuous_coord _ _)
      (continuous_coord _ _) (continuous_coord _ _) (fun σ => ?_) (fun σ => ?_)
    · rw [signal_signed haj, projection_single, projection_single]
    · rw [signal_signed hak, projection_single, projection_single, one_mul]
  have hp := hc 1 (by simp)
  have hm := hc (-1) (by simp)
  simp only [neg_one_mul, covariance_neg_left] at hm
  exact abs_le'.mpr ⟨by simpa only [one_mul] using hp, hm⟩

/-- The free two-point function of the graph. -/
def pair (a : Fin N) (u v : E → I) (J : E → ℝ) (w A : I → Fin N → ℝ) (l m : I) : ℝ :=
  mean (graphAction u v J w A) fun σ => (σ l).val a * (σ m).val a

omit [DecidableEq I] in
theorem covariance_axis (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0) (l m : I) :
    covariance (graphAction u v J w A) (fun σ => (σ l).val a) (fun σ => (σ m).val a) =
      pair a u v J w A l m := by
  rw [covariance, mean_axis hw ha, zero_mul, sub_zero, pair]

theorem pair_nonneg (hJ : ∀ e, 0 ≤ J e) (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0) (l m : I) :
    0 ≤ pair a u v J w A l m := by
  have h := mean_pair_nonneg hJ hw ha l m (φ := fun _ => 1) (u := u) (v := v) continuous_const
    (fun _ _ => rfl) (fun _ => zero_le_one)
  simp only [one_mul] at h
  exact h

theorem covariance_le_pair (hJ : ∀ e, 0 ≤ J e) (hw : ∀ i, w i a = 0) (hA : ∀ i j, 0 ≤ A i j)
    (ha : ∀ i, A i a = 0) (haj : a ≠ j) (hak : a ≠ k) (l m : I) :
    |covariance (graphAction u v J w A) (fun σ => (σ l).val j) (fun σ => (σ m).val k)| ≤
      pair a u v J w A l m :=
  (abs_covariance_le (admits_graphAction u v hJ hw hA ha) haj hak l m).trans_eq
    (covariance_axis hw ha l m)

/-- A bounded reading of another component does not enlarge the two-point function. -/
theorem abs_triple_le (hJ : ∀ e, 0 ≤ J e) (hw : ∀ i, w i a = 0) (ha : ∀ i, A i a = 0)
    (haj : a ≠ j) (i l m : I) :
    |mean (graphAction u v J w A) (fun σ => (σ i).val j * ((σ l).val a * (σ m).val a))| ≤
      pair a u v J w A l m := by
  have hH := continuous_graphAction (N := N) u v J w A
  have hX := continuous_coord (N := N) i j
  have hP : Continuous fun σ : I → Spin N => (σ l).val a * (σ m).val a :=
    (continuous_coord l a).mul (continuous_coord m a)
  have hc (t : ℝ) (ht : |t| ≤ 1) :
      t * mean (graphAction u v J w A) (fun σ => (σ i).val j * ((σ l).val a * (σ m).val a)) ≤
        pair a u v J w A l m := by
    have h := mean_pair_nonneg hJ hw ha l m (φ := fun σ => 1 - t * (σ i).val j) (u := u) (v := v)
      (continuous_const.sub (hX.const_mul t))
      (fun ε σ => by rw [FixedCenter.Large.Sign.flip_other _ _ _ haj.symm])
      (fun σ => by
        have h₁ := abs_coord_le i j σ
        have h₂ : |t * (σ i).val j| ≤ 1 := by
          rw [abs_mul]
          exact (mul_le_mul ht h₁ (abs_nonneg _) zero_le_one).trans_eq (one_mul 1)
        linarith [(abs_le.mp h₂).2])
    simp only [sub_mul, one_mul, mul_assoc t] at h
    have hT : Continuous fun σ : I → Spin N =>
        t * ((σ i).val j * ((σ l).val a * (σ m).val a)) := (hX.mul hP).const_mul t
    rw [LayerBridge.Capacity.mean_sub _ hP hT hH, LayerBridge.Capacity.mean_const_mul] at h
    exact sub_nonneg.mp h
  exact abs_le'.mpr ⟨by simpa only [one_mul] using hc 1 (by simp),
    by simpa only [neg_mul, one_mul] using hc (-1) (by simp)⟩

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Decay
end
