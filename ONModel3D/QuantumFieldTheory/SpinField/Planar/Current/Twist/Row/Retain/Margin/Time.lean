module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Subset

/-! The time spent in a chart, counted on the actual graph. The chart may
be altered off the panel to name an arbitrary incoming vertex. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin

open MeasureTheory NonGaussian Bridge Bridge.Arm Bridge.Occupation Relative Relative.Weak
open scoped ENNReal
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    {P f : Site → I} {A : Finset Site} {q : I → ℝ}

omit [Fintype I] in
theorem spent_image (he : ∀ z ∈ A, f z = P z) (hi : Set.InjOn P A) {h : History I}
    (h₀ : 0 ≤ h 0) (h₁ : h 0 ≤ 1) :
    (clock f).spent A h = Marked.stay (A.image P) (h 0) := by
  simp only [Clock.spent, clock, time_eq h₀ h₁, Marked.stay, Finset.sum_image hi]
  exact Finset.sum_congr rfl fun x hx => by rw [he x hx]

variable (g : Bridge.Graph I E)

theorem total_power (hq : 0 ≤ q) (hu : q ≤ 1) (he : ∀ z ∈ A, f z = P z)
    (hi : Set.InjOn P A) (a b : I) (k : ℕ) :
    Marked.total g q a b (fun r => ENNReal.ofReal (Marked.stay (A.image P) r ^ k)) =
      ENNReal.ofReal ((clock f).power (Marked.law g q a b) A k) := by
  let _ := Marked.law_finite g a b hq
  rw [Marked.law_total _ _ _ _ (by unfold Marked.stay; fun_prop), Clock.power,
    ofReal_integral_eq_lintegral_ofReal ((clock f).integrable_power _ _ _)
      (Filter.Eventually.of_forall fun s => pow_nonneg (Clock.nonneg _ _ s) _)]
  apply lintegral_congr_ae
  filter_upwards [Marked.law_bound g a b hq] with h hh
  rw [spent_image he hi hh.1 (hh.2.trans hu)]

theorem row_image (hq : 0 ≤ q) (hu : q ≤ 1) (he : ∀ z ∈ A, f z = P z)
    (hi : Set.InjOn P A) (a : I) (k : ℕ) :
    ∑ b ∈ A.image P, Marked.total g q a b (fun r => ENNReal.ofReal
      (Marked.stay (A.image P) r ^ k)) =
        ENNReal.ofReal (Relative.row (clock f) (Relative.family g q a f) A k) := by
  rw [Relative.row, ENNReal.ofReal_sum_of_nonneg (fun _ _ => Clock.power_nonneg ..),
    Finset.sum_image hi]
  refine Finset.sum_congr rfl fun x hx => ?_
  rw [total_power g hq hu he hi, ← he x hx]
  rfl

theorem subset {T Y D : Finset I} {M : ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) (hM : 0 < M) (a : I)
    (ht : T ⊆ D) (hy : Y ⊆ D) (k : ℕ) :
    ∑ b ∈ T, Marked.total g q a b (fun r => ENNReal.ofReal (Marked.unitTime Y M r ^ k)) ≤
      (∑ b ∈ D, Marked.total g q a b (fun r => ENNReal.ofReal (Marked.stay D r ^ k))) /
        ENNReal.ofReal (M^k) := by
  rw [div_eq_mul_inv,Finset.sum_mul]
  refine (Finset.sum_le_sum (s := T) (g := fun b => Marked.total g q a b
    (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) * (ENNReal.ofReal (M^k))⁻¹) ?_).trans
    (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => zero_le))
  intro b _
  have hm : Measurable (fun r => ENNReal.ofReal (Marked.stay D r ^ k)) := by
    unfold Marked.stay; fun_prop
  rw [Marked.law_total _ _ _ _ ((Marked.measurable_unitTime Y M).pow_const k).ennreal_ofReal,
    Marked.law_total _ _ _ _ hm,← lintegral_mul_const _
      (show Measurable (fun h : History I => ENNReal.ofReal (Marked.stay D (h 0)^k))
        from hm.comp (measurable_pi_apply 0))]
  apply lintegral_mono_ae
  filter_upwards [Marked.law_bound g a b hq] with h hh
  have hn (x : I) : 0 ≤ 1-h 0 x := sub_nonneg.mpr ((hh.2.trans hu) x)
  have hs : Marked.stay Y (h 0) ≤ Marked.stay D (h 0) :=
    Finset.sum_le_sum_of_subset_of_nonneg hy (fun x _ _ => hn x)
  rw [Marked.unitTime,div_pow,ENNReal.ofReal_div_of_pos (pow_pos hM _),div_eq_mul_inv]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
    (pow_le_pow_left₀ (Finset.sum_nonneg fun x _ => hn x) hs k)) _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Retain.Margin
