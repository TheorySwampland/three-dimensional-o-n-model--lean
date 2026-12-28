module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Regular.Mark

/-!
# Wick estimate at the innermost lattice scale

A fixed number of marked sites use the magnetic unit at their common
separation scale. Each integrated leg has its own signed coefficients,
support, center, amplitude and radius. Its radius is allowed to reach
the marked physical width.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction

open Critical Critical.Interaction Scaling Filter
open scoped Topology

open MeasureTheory NonGaussian QFTInfra.Field.CorrelationFunction

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {z : Spacing → Spacing} {μ : FieldLaw 2} {Δ B : ℝ} {M : MomentFamily 2}
    {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {D : Calibration}

open SmallWindow

/-- Arbitrarily many marked sites, with independent colors and no
restriction on coincidences involving the integrated sites. -/
theorem small_window_pinned_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (m n : ℕ) {d r c : ℝ}
    (hd : Δ < d) (hd' : d < 1) (hr : 0 < r) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, ∀ s : Fin m → Site,
      ∀ b : Fin m → Fin (2 : ℕ+).val, ∀ u : Fin n → ℝ, ∀ x : Fin n → Site,
      ∀ Y : Fin n → Finset Site, ∀ g : Fin n → Site → ℝ,
      ∀ l : Fin n → Fin (2 : ℕ+).val, ∀ A : Fin n → ℝ,
      (∀ i j, i ≠ j → c * (R.val : ℝ) ≤ ‖s j - s i‖) →
      (∀ i, a.val * (R.val : ℝ) ≤ u i) → (∀ i, u i ≤ 1) → (∀ i, 0 ≤ A i) →
      (∀ i y, y ∈ Y i → |g i y| ≤ A i) →
      (∀ i y, y ∈ Y i → a.val * ‖y - x i‖ ≤ r * u i) →
      |∫ σ, (∏ i, (z (inverseWidth R)).val * (σ (s i)).val (b i)) *
        (∏ j, ∑ y ∈ Y j, a.val ^ 3 * (z a).val * g j y * (σ y).val (l j)) ∂ν.toMeasure| ≤
        L * ∏ j, A j * (u j) ^ (3 - d) := by
  obtain ⟨C₁, _, h₁⟩ := width_pair_bound hν hS h hc
  obtain ⟨C₂, _, h₂⟩ := width_row_bound hν hS h hd hd' r
  obtain ⟨C₃, hC₃, h₃⟩ := Leg.window_variance_bound hν hS h hd hd' hr
  let C := max 1 (max C₁ (max C₂ C₃))
  have hC : 1 ≤ C := le_max_left _ _
  have hC₀ : 0 < C := one_pos.trans_le hC
  have h₁' : C₁ ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have h₂' : C₂ ≤ C := (le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  have h₃' : C₃ ≤ C := (le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))
  refine ⟨((((m + n : ℕ) : ℝ) + 1) * C) ^ (m + n), by positivity, ?_⟩
  filter_upwards [h₂, h₃] with a hrow hvar R s b u x Y g l A hsep hu hu' hA hg hs
  let P (i : Fin m) := Leg.pin z R (s i)
  let X (i : Fin n) := Leg.window z a (Y i) (g i)
  let e (i : Fin n) := A i * (u i) ^ (3 - d)
  have ha (i) : a.val ≤ u i := (le_mul_of_one_le_right a.property.le
    (show (1 : ℝ) ≤ R.val by exact_mod_cast R.pos)).trans (hu i)
  have he (i) : 0 ≤ e i :=
    mul_nonneg (hA i) (Real.rpow_nonneg (a.property.le.trans (ha i)) _)
  have hw (i) : (∫ σ, (X i).positive.read 0 σ ^ 2 ∂ν.toMeasure) ≤ C₃ * e i ^ 2 :=
    hvar (u i) (x i) (Y i) (g i) (A i) (ha i) (hu' i) (hA i) (hg i) (hs i)
  have hp (i j) (hij : i ≠ j) : Leg.pair ν (P i) (P j) ≤ C :=
    (Leg.pair_pin_pin_le hν z R (s i) (s j)).trans ((h₁ R _ (hsep i j hij)).trans h₁')
  have hq (i j) : Leg.pair ν (P i) (X j) ≤ C * e j := by
    have hb := hrow R (u j) (x j) (s i) (Y j) (hu j) (hu' j) (hs j)
    refine (Leg.pair_pin_window_le hν z R (s i) a (hg j)).trans
      ((mul_le_mul_of_nonneg_left hb (hA j)).trans ?_)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_right h₂' (he j)
  have hx (i j) : Leg.pair ν (X i) (X j) ≤ C * (e i * e j) :=
    (Leg.pair_window_le hC₃.le (he i) (he j) (hw i) (hw j)).trans
      (mul_le_mul_of_nonneg_right h₃' (mul_nonneg (he i) (he j)))
  simpa only [P, X, e, Leg.pin, Leg.window, Leg.read, Finset.sum_singleton] using
    Leg.wick_append hν P X b l hC he hp hq hx

/-- Two marked sites of the same color against any product of magnetic
windows with a common reference center. The bound is uniform in the
integer separation width, including bounded width sequences. -/
theorem small_window_marked_bound (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (n : ℕ) {d r c : ℝ}
    (hd : Δ < d) (hd' : d < 1) (hr : 0 < r) (hc : 0 < c) :
    ∃ L : ℝ, 0 < L ∧ ∀ᶠ a in (atBot : Filter Spacing), ∀ R : ℕ+, ∀ s t : Site,
      ∀ i : Fin 2, ∀ u : Fin n → ℝ, ∀ x : Site, ∀ Y : Fin n → Finset Site,
      ∀ g : Fin n → Site → ℝ, ∀ l : Fin n → Fin 2, ∀ A : Fin n → ℝ,
      c * (R.val : ℝ) ≤ ‖t - s‖ →
      (∀ j, a.val * (R.val : ℝ) ≤ u j) → (∀ j, u j ≤ 1) → (∀ j, 0 ≤ A j) →
      (∀ j y, y ∈ Y j → |g j y| ≤ A j) →
      (∀ j y, y ∈ Y j → a.val * ‖y - x‖ ≤ r * u j) →
      |∫ σ, (z (inverseWidth R)).val ^ 2 * (σ s).val i * (σ t).val i *
        (∏ j, ∑ y ∈ Y j, a.val ^ 3 * (z a).val * g j y * (σ y).val (l j)) ∂ν.toMeasure| ≤
        L * ∏ j, A j * (u j) ^ (3 - d) := by
  obtain ⟨L, hL, he⟩ := small_window_pinned_bound hν hS h 2 n hd hd' hr hc
  refine ⟨L, hL, ?_⟩
  filter_upwards [he] with a ha R s t i u x Y g l A hsep hu hu' hA hg hs
  have hp (j k : Fin 2) (hjk : j ≠ k) : c * (R.val : ℝ) ≤ ‖![s, t] k - ![s, t] j‖ := by
    fin_cases j <;> fin_cases k
    · exact (hjk rfl).elim
    · exact hsep
    · exact hsep.trans_eq (norm_sub_rev t s)
    · exact (hjk rfl).elim
  have hq (σ : SpinConfiguration 2) :
      (∏ j : Fin 2, (z (inverseWidth R)).val * (σ (![s, t] j)).val i) =
        (z (inverseWidth R)).val ^ 2 * (σ s).val i * (σ t).val i := by
    simp only [Fin.prod_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  simpa only [hq] using ha R ![s, t] (fun _ => i) u (fun _ => x) Y g l A hp hu hu' hA hg hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction
end
