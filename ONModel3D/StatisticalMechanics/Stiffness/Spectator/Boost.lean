module

public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Second
public import ONModel3D.StatisticalMechanics.Stiffness.Spectator.Strength
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Cylinder.Graph

/-! The additional weight of the third colour is paid by doubling the couplings on
the edges where the table of angles is not a gradient. Increasing the couplings
of the remaining components increases the integral -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator


open scoped ENNReal ComplexOrder ComplexConjugate
open MeasureTheory PhaseDiagram LeeYang FixedCenter.Large FixedCenter.Large.Plane
open FixedCenter.Large.Cylinder
open QuantumFieldTheory.SpinField.Critical.AngularCharge
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {I E : Type} [Fintype I] [Fintype E] {N : ℕ+} {a b c : Fin N}
  {u v : E → I} {J J₁ J₂ : E → ℝ} {h : I → ℝ} {α : E → ℝ}

open scoped Classical in
/-- Twice the couplings on a set of edges. -/
def doubled (S : Finset E) (J : E → ℝ) (e : E) : ℝ := J e * if e ∈ S then 2 else 1

omit [Fintype E] in
theorem le_doubled (S : Finset E) (hJ : ∀ e, 0 ≤ J e) (e : E) : J e ≤ doubled S J e := by
  classical
  refine le_mul_of_one_le_right (hJ e) ?_
  split_ifs <;> norm_num

/-- The bonus of the third colour costs at most a factor two on the crossing edges. -/
theorem bright_le_colour [DecidableEq I] (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) {S : Finset E} {φ : I → ℝ}
    (hφ : ∀ e, e ∉ S → α e = φ (v e) - φ (u e)) :
    bright a b c u v J h δ α ≤
      colour a b c u v J (doubled S J) h α (plain u v (doubled S J) h) := by
  classical
  let f (e : E) : ℝ := if e ∈ S then 2 else 1
  have hf (e : E) : 1 ≤ f e := by
    simp only [f]
    split_ifs <;> norm_num
  have hJ' (e : E) : 0 ≤ doubled S J e := (hJ e).trans (le_doubled S hJ e)
  have hw (l : Ring I E) : ringWeight u v (Sum.elim (doubled S J) h) 0 l =
      ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (passage f l) :=
    ringWeight_mul (fun e => zero_le_one.trans (hf e)) l
  rw [bright, colour_gas hab hac hbc hJ hh, colour_gas hab hac hbc hJ' hh, gas_even, gas_even]
  refine soup_mono (fun l => ?_) le_rfl 0
  have hp := one_le_passage hf l
  change ringWeight u v (Sum.elim J h) 0 l * ENNReal.ofReal (Real.cosh (flux α l)) +
    free u v (third u v J h δ α) l ≤ ringWeight u v (Sum.elim (doubled S J) h) 0 l *
      ENNReal.ofReal (Real.cosh (flux α l)) + free u v (plain u v (doubled S J) h) l
  by_cases hn : ringVisits u v l none = 0
  · simp only [free, hn, ite_true, third]
    have e1 : plain u v (doubled S J) h l =
        plain u v (doubled S J) h l * ENNReal.ofReal 1 := by simp
    rw [e1, weight_add (bonus_pos _ _).le, weight_add zero_le_one, hw, mul_assoc,
      ← ENNReal.ofReal_mul (zero_le_one.trans hp)]
    by_cases hc : IsClosed (source (head u) (tail v)) (target (head u) (tail v)) l.2
    · refine mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal ?_)
      have hcp : 0 < Real.cosh (flux α l) + 1/2 * 1 := by
        have := Real.cosh_pos (flux α l)
        linarith
      by_cases hx : flux α l = 0
      · rw [hx] at hcp
        rw [hx, bonus_zero h0]
        exact le_mul_of_one_le_left hcp.le hp
      · obtain ⟨i,e,he,heS⟩ := exists_crossing hφ hc hn hx
        have h2 : 2 ≤ passage f l := by
          have := le_passage hf he
          simpa [f, heS] using this
        have h3 := bonus_le_two h0 (flux α l)
        have h4 := mul_le_mul_of_nonneg_right h2 hcp.le
        linarith
    · have hz : ringWeight u v (Sum.elim J h) 0 l = 0 := ite_eq_right hc
      rw [hz, zero_mul]
      exact zero_le
  · simp only [free, hn, ite_false, add_zero, hw]
    refine mul_le_mul' (le_mul_of_one_le_right' ?_) le_rfl
    exact ENNReal.one_le_ofReal.mpr hp

/-- The exponent of the rotated weight as a positive combination. -/
theorem combination_exponent (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ₁ : ∀ e, 0 ≤ J₁ e)
    (hJ₂ : ∀ e, 0 ≤ J₂ e) (hh : ∀ i, 0 ≤ h i) :
    Combination hab (fun σ : I → Spin N => twist u v J₂ a b α σ +
      ((energy a u v J₂ h (excess a b c u v J₁ J₂ J₂) σ : ℝ) : ℂ)) := by
  let K := ((Finset.univ.erase a).erase b).erase c
  have hK (k : Fin N) (hk : k ∈ K) : k ≠ a ∧ k ≠ b := by
    obtain ⟨-,h2⟩ := Finset.mem_erase.mp hk
    obtain ⟨h3,h4⟩ := Finset.mem_erase.mp h2
    exact ⟨(Finset.mem_erase.mp h4).1,h3⟩
  have h1 : Combination hab fun σ : I → Spin N => ∑ e, ((J₂ e : ℝ) : ℂ) *
      (((σ (u e)).val c : ℂ) * ((σ (v e)).val c : ℂ)) := Combination.sum _ fun e _ =>
    Combination.term ((Term.other hab (u e) hac.symm hbc.symm).mul
      (Term.other hab (v e) hac.symm hbc.symm)) (hJ₂ e)
  have h2 : Combination hab fun σ : I → Spin N => ∑ e, ∑ k ∈ K, ((J₁ e : ℝ) : ℂ) *
      (((σ (u e)).val k : ℂ) * ((σ (v e)).val k : ℂ)) := Combination.sum _ fun e _ =>
    Combination.sum _ fun k hk => Combination.term ((Term.other hab (u e) (hK k hk).1 (hK k hk).2).mul
      (Term.other hab (v e) (hK k hk).1 (hK k hk).2)) (hJ₁ e)
  have h3 : Combination hab fun σ : I → Spin N => ∑ e,
      ((((J₂ e * (Real.exp (α e) / 2) : ℝ) : ℂ) *
          (conj (coord a b (σ (u e))) * coord a b (σ (v e)))) +
        (((J₂ e * (Real.exp (-α e) / 2) : ℝ) : ℂ) *
          (coord a b (σ (u e)) * conj (coord a b (σ (v e)))))) := Combination.sum _ fun e _ =>
    (Combination.term ((Term.positive hab (u e)).conjugate.mul (Term.positive hab (v e)))
      (mul_nonneg (hJ₂ e) (by positivity))).add
        (Combination.term ((Term.positive hab (u e)).mul (Term.positive hab (v e)).conjugate)
          (mul_nonneg (hJ₂ e) (by positivity)))
  have h4 : Combination hab fun σ : I → Spin N => ∑ i,
      ((((h i / 2 : ℝ) : ℂ) * coord a b (σ i)) + (((h i / 2 : ℝ) : ℂ) * conj (coord a b (σ i)))) :=
    Combination.sum _ fun i _ => (Combination.term (Term.positive hab i)
      (div_nonneg (hh i) zero_le_two)).add (Combination.term (Term.positive hab i).conjugate
        (div_nonneg (hh i) zero_le_two))
  refine (congrArg (Combination hab) (funext fun σ => ?_)).mp (((h1.add h2).add h3).add h4)
  have e0 := total_eq (i := a) (j := b) u v J₂ α σ
  have e1 : (energy a u v J₂ h (excess a b c u v J₁ J₂ J₂) σ : ℝ) =
      LayerBridge.Capacity.exchange u v J₂ σ + (rest a b c u v J₁ σ - rest a b c u v J₂ σ) +
        projection h a σ := by
    rw [FixedCenter.Large.Plane.energy, excess, visibleExchange_eq (c := c) hab]
    ring
  have hc : c ∈ (Finset.univ.erase a).erase b :=
    Finset.mem_erase.mpr ⟨hbc.symm,Finset.mem_erase.mpr ⟨hac.symm,Finset.mem_univ c⟩⟩
  have e2 : total a b u v J₂ α σ + ((rest a b c u v J₁ σ - rest a b c u v J₂ σ : ℝ) : ℂ) =
      ∑ e, (((J₂ e : ℝ) : ℂ) * (((σ (u e)).val c : ℂ) * ((σ (v e)).val c : ℂ)) +
        (∑ k ∈ K, ((J₁ e : ℝ) : ℂ) * (((σ (u e)).val k : ℂ) * ((σ (v e)).val k : ℂ))) +
          ((((J₂ e * (Real.exp (α e) / 2) : ℝ) : ℂ) *
            (conj (coord a b (σ (u e))) * coord a b (σ (v e)))) +
          (((J₂ e * (Real.exp (-α e) / 2) : ℝ) : ℂ) *
            (coord a b (σ (u e)) * conj (coord a b (σ (v e))))))) := by
    rw [rest_eq_sum hab hac hbc, rest_eq_sum hab hac hbc, ← Finset.sum_sub_distrib, total]
    push_cast
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [edge_expand hab, ← Finset.add_sum_erase _ _ hc, ← Finset.mul_sum]
    push_cast
    ring
  have e3 : ((projection h a σ : ℝ) : ℂ) = ∑ i,
      ((((h i / 2 : ℝ) : ℂ) * coord a b (σ i)) + (((h i / 2 : ℝ) : ℂ) * conj (coord a b (σ i)))) := by
    rw [projection]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [coord, map_add, map_mul, Complex.conj_ofReal, Complex.conj_I]
    ring
  calc
    _ = (total a b u v J₂ α σ + ((rest a b c u v J₁ σ - rest a b c u v J₂ σ : ℝ) : ℂ)) +
        ((projection h a σ : ℝ) : ℂ) := by
      rw [e2, e3]
      simp only [Finset.sum_add_distrib]
    _ = _ := by
      rw [e0, e1]
      push_cast
      ring

/-- Stronger couplings of the remaining components increase the rotated integral. -/
theorem spun_mono (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hJ₁ : ∀ e, 0 ≤ J₁ e)
    (hJ : ∀ e, J₁ e ≤ J₂ e) (hh : ∀ i, 0 ≤ h i) (α : E → ℝ) :
    spun a b u v J₂ (energy (N := N) a u v J₂ h (excess a b c u v J₁ J₂ J₂)) α ≤
      spun a b u v J₂ (energy a u v J₂ h 0) α := by
  let K := ((Finset.univ.erase a).erase b).erase c
  have hK (k : Fin N) (hk : k ∈ K) : k ≠ a ∧ k ≠ b := by
    obtain ⟨-,h2⟩ := Finset.mem_erase.mp hk
    obtain ⟨h3,h4⟩ := Finset.mem_erase.mp h2
    exact ⟨(Finset.mem_erase.mp h4).1,h3⟩
  have hG : Combination hab fun σ : I → Spin N => ∑ e, ∑ k ∈ K, ((J₂ e - J₁ e : ℝ) : ℂ) *
      (((σ (u e)).val k : ℂ) * ((σ (v e)).val k : ℂ)) := Combination.sum _ fun e _ =>
    Combination.sum _ fun k hk => Combination.term ((Term.other hab (u e) (hK k hk).1 (hK k hk).2).mul
      (Term.other hab (v e) (hK k hk).1 (hK k hk).2)) (sub_nonneg.mpr (hJ e))
  have hm := integral_exp_mono (combination_exponent (u := u) (v := v) (α := α) hab hac hbc hJ₁
    (fun e => (hJ₁ e).trans (hJ e)) hh) hG
  have h1 := (Complex.le_def.mp hm).1
  unfold spun
  simp only [Complex.ofReal_exp, ← Complex.exp_add]
  refine h1.trans_eq (congrArg Complex.re (integral_congr_ae (.of_forall fun σ => ?_)))
  refine congrArg Complex.exp ?_
  rw [add_assoc]
  refine congrArg (twist u v J₂ a b α σ + ·) ?_
  have e1 : (∑ e, ∑ k ∈ K, ((J₂ e - J₁ e : ℝ) : ℂ) *
      (((σ (u e)).val k : ℂ) * ((σ (v e)).val k : ℂ))) =
        ((rest a b c u v J₂ σ - rest a b c u v J₁ σ : ℝ) : ℂ) := by
    rw [rest_eq_sum hab hac hbc, rest_eq_sum hab hac hbc, ← Finset.sum_sub_distrib]
    push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [← Finset.mul_sum]
    ring
  rw [e1, ← Complex.ofReal_add]
  refine congrArg _ ?_
  simp only [FixedCenter.Large.Plane.energy, excess, visibleExchange_eq (c := c) hab, Pi.zero_apply]
  ring

/-- The bright integral is at most the rotated integral with doubled couplings on the
edges where the table is not a gradient. -/
theorem bright_le [DecidableEq I] (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hJ : ∀ e, 0 ≤ J e) (hh : ∀ i, 0 ≤ h i) {δ : ℝ} (h0 : 0 < δ) {S : Finset E} {φ : I → ℝ}
    (hφ : ∀ e, e ∉ S → α e = φ (v e) - φ (u e)) :
    bright a b c u v J h δ α ≤
      ENNReal.ofReal (spun a b u v (doubled S J) (energy (N := N) a u v (doubled S J) h 0) α) := by
  have hJ' (e : E) : 0 ≤ doubled S J e := (hJ e).trans (le_doubled S hJ e)
  refine (bright_le_colour hab hac hbc hJ hh h0 hφ).trans ?_
  rw [colour_spun hab hac hbc hJ' hh hJ' hh]
  exact ENNReal.ofReal_le_ofReal (spun_mono hab hac hbc hJ (le_doubled S hJ) hh α)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Spectator
end
