module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Small
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Perp

/-! The marked integral of the fourth power of the flow. A slightly stronger coupling
on the support of the table bounds the number of passages in the exponential -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J : E → ℝ} {h : I → ℝ} {α : E → ℝ}

open scoped Classical in
/-- The couplings with an exponential factor on a set of edges. -/
def stronger (S : Finset E) (θ : ℝ) (J : E → ℝ) (e : E) : ℝ :=
  J e * if e ∈ S then Real.exp θ else 1

omit [Fintype E] in
theorem le_stronger (S : Finset E) {θ : ℝ} (hθ : 0 ≤ θ) (hJ : ∀ e, 0 ≤ J e) (e : E) :
    J e ≤ stronger S θ J e := by
  classical
  refine le_mul_of_one_le_right (hJ e) ?_
  split_ifs
  · exact Real.one_le_exp hθ
  · exact le_rfl

theorem sum_stronger_le {S : Finset E} {K V : ℝ} (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V)
    (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) : ∑ e, (stronger S V⁻¹ J e - J e) ≤ 2 * K := by
  classical
  have hv : 0 < V := by linarith
  have h1 : ∑ e, (stronger S V⁻¹ J e - J e) = ∑ e ∈ S, J e * (Real.exp V⁻¹ - 1) := by
    rw [← Finset.sum_subset (Finset.subset_univ S) fun e _ he => by simp [stronger, he]]
    exact Finset.sum_congr rfl fun e he => by simp only [stronger, he, ite_true]; ring
  have h2 : 0 ≤ Real.exp V⁻¹ - 1 := sub_nonneg.mpr (Real.one_le_exp (inv_nonneg.mpr hv.le))
  have h3 : Real.exp V⁻¹ - 1 ≤ 2 * V⁻¹ := by
    have hx1 : V⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hV
    have hx0 : 0 ≤ V⁻¹ := inv_nonneg.mpr hv.le
    have h4 := Real.abs_exp_sub_one_sub_id_le (x := V⁻¹) (by rwa [abs_of_nonneg hx0])
    have h5 := (abs_le.mp h4).2
    nlinarith
  rw [h1]
  calc
    _ ≤ ∑ _e ∈ S, K * (2 * V⁻¹) := Finset.sum_le_sum fun e he =>
      mul_le_mul (hJK e he) h3 h2 hK
    _ = S.card * (K * (2 * V⁻¹)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ V * (K * (2 * V⁻¹)) := mul_le_mul_of_nonneg_right hS (by positivity)
    _ = 2 * K := by
      field_simp

/-- A stronger coupling of the third component changes the integral by a bounded factor. -/
theorem colour_stronger_le (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {J₁ : E → ℝ} (h1 : ∀ e, J e ≤ J₁ e) {C : ℝ} (hC : ∑ e, (J₁ e - J e) ≤ C) :
    colour a b c u v J J h 0 (plain u v J₁ h) ≤
      ENNReal.ofReal (Real.exp C) * base (N := N) a b c u v J h := by
  rw [base, colour_plain hab hac hbc (fun e => (hJ e).trans (h1 e)) hh,
    colour_plain hab hac hbc hJ hh, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono fun σ => ?_
  rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
  refine mul_le_mul' (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.mpr ?_)) le_rfl
  have h2 : axisEnergy c u v J₁ σ - axisEnergy c u v J σ ≤ C := by
    refine le_trans ?_ hC
    rw [axisEnergy, axisEnergy, ← Finset.sum_sub_distrib]
    refine Finset.sum_le_sum fun e _ => ?_
    rw [← sub_mul]
    refine mul_le_of_le_one_right (sub_nonneg.mpr (h1 e)) ?_
    have h3 := abs_component_le c σ (some (u e))
    have h4 := abs_component_le c σ (some (v e))
    change |(σ (u e)).val c| ≤ 1 at h3
    change |(σ (v e)).val c| ≤ 1 at h4
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) h3).trans h4
  linarith

/-- The fourth power of the flow has a marked integral of the order of the fourth power
of the size of the support. -/
theorem mark_fourth_le (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ : ∀ e, 0 ≤ J e)
    (hh : ∀ i, 0 ≤ h i) {S : Finset E} (h0 : ∀ e, e ∉ S → α e = 0) (h1 : ∀ e, |α e| ≤ 1)
    {K V : ℝ} (hK : 0 ≤ K) (hJK : ∀ e ∈ S, J e ≤ K) (hV : 1 ≤ V) (hS : (S.card : ℝ) ≤ V) :
    mark a b c u v J h (powered u v J h α 4) ≤
      ENNReal.ofReal (24 * V ^ 4 * Real.exp (2 * K)) * base (N := N) a b c u v J h := by
  classical
  have hv : 0 < V := by linarith
  let J₁ := stronger S V⁻¹ J
  have hJ₁ := le_stronger S (inv_nonneg.mpr hv.le) hJ
  let r : ℝ := V⁻¹ ^ 4 / 24
  have hr : 0 < r := by positivity
  have hle : plain u v J h + (fun l => ENNReal.ofReal r * powered u v J h α 4 l) ≤
      plain u v J₁ h := by
    intro l
    have hw : ringWeight u v (Sum.elim J₁ h) 0 l = ringWeight u v (Sum.elim J h) 0 l *
        ENNReal.ofReal (Real.exp (V⁻¹ * passes S l)) := by
      rw [← passage_exp S V⁻¹ l]
      exact ringWeight_mul (fun e => by split_ifs <;> positivity) l
    have hp := passes_nonneg S l
    have hx : |flux α l| ≤ passes S l := by simpa using abs_flux_le h0 h1 l
    have he : 1 + r * flux α l ^ 4 ≤ Real.exp (V⁻¹ * passes S l) := by
      have h2 := Real.sum_le_exp_of_nonneg (mul_nonneg (inv_nonneg.mpr hv.le) hp) 5
      have h3 : flux α l ^ 4 ≤ passes S l ^ 4 := by
        have h4 := pow_le_pow_left₀ (abs_nonneg _) hx 4
        rwa [(by decide : Even 4).pow_abs] at h4
      have h5 : (0:ℝ) ≤ V⁻¹ * passes S l := mul_nonneg (inv_nonneg.mpr hv.le) hp
      have h6 : r * flux α l ^ 4 ≤ (V⁻¹ * passes S l) ^ 4 / 24 := by
        calc
          _ ≤ r * passes S l ^ 4 := mul_le_mul_of_nonneg_left h3 hr.le
          _ = _ := by
            simp only [r]
            ring
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, pow_zero] at h2
      norm_num at h2
      have h7 : 0 ≤ (V⁻¹ * passes S l) ^ 2 := by positivity
      have h8 : 0 ≤ (V⁻¹ * passes S l) ^ 3 := by positivity
      linarith
    change 2⁻¹ * ringWeight u v (Sum.elim J h) 0 l + ENNReal.ofReal r *
      (2⁻¹ * ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (flux α l ^ 4)) ≤
        2⁻¹ * ringWeight u v (Sum.elim J₁ h) 0 l
    rw [hw]
    refine le_trans (le_of_eq ?_) (mul_le_mul' le_rfl (mul_le_mul' le_rfl
      (ENNReal.ofReal_le_ofReal he)))
    rw [ENNReal.ofReal_add zero_le_one (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_mul hr.le]
    ring
  have h2 : ENNReal.ofReal r * mark a b c u v J h (powered u v J h α 4) ≤
      ENNReal.ofReal (Real.exp (2 * K)) * base (N := N) a b c u v J h := by
    rw [← mark_const_mul]
    exact (le_add_of_nonneg_left zero_le).trans ((add_mark_le hJ hh hle).trans
      (colour_stronger_le hab hac hbc hJ hh hJ₁ (sum_stronger_le hV hS hK hJK)))
  have h3 := mul_le_mul' (le_refl (ENNReal.ofReal r⁻¹)) h2
  rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le),
    ← ENNReal.ofReal_mul (inv_nonneg.mpr hr.le), inv_mul_cancel₀ hr.ne', ENNReal.ofReal_one,
    one_mul] at h3
  refine h3.trans_eq (congrArg (fun x => ENNReal.ofReal x * _) ?_)
  simp only [r]
  field_simp

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
