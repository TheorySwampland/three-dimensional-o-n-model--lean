module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! Boundary errors of lattice sums under translations in a fixed finite window.
Compare both boxes with a single larger box containing all translates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal

open Filter StatisticalMechanics StatisticalMechanics.PhaseDiagram.Pressure
open scoped Topology

private theorem abs_sum_box_sub_le {d R : ℕ} {T : Finset Site} (hs : T ⊆ box (R + d))
    (hc : T.card = (box R).card) {F : Site → ℝ} (hF : ∀ x, |F x| ≤ 1) :
    |(∑ x ∈ box (R + d), F x) - (∑ x ∈ T, F x)| ≤
      (2 * ((R : ℝ) + d) + 1) ^ 3 - (2 * (R : ℝ) + 1) ^ 3 := by
  rw [← Finset.sum_sdiff_eq_sub hs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  refine (Finset.sum_le_card_nsmul _ _ 1 (fun x _ => hF x)).trans_eq ?_
  rw [nsmul_eq_mul, mul_one, Finset.card_sdiff_of_subset hs,
    Nat.cast_sub (Finset.card_le_card hs), hc, box_card, box_card]
  push_cast
  rfl

private theorem box_card_diff_le {d R : ℕ} (hd : d ≤ R) (hR : 1 ≤ R) :
    (2 * ((R : ℝ) + d) + 1) ^ 3 - (2 * (R : ℝ) + 1) ^ 3 ≤
      98 * ((d : ℝ) + 1) * (R : ℝ) ^ 2 := by
  have hd' : (d : ℝ) ≤ R := by exact_mod_cast hd
  have hR' : (1 : ℝ) ≤ R := by exact_mod_cast hR
  let A := 2 * ((R : ℝ) + d) + 1
  let B := 2 * (R : ℝ) + 1
  have ha : A ≤ 5 * R := by unfold A; linarith
  have hb : B ≤ 3 * R := by unfold B; linarith
  have ha₀ : 0 ≤ A := by unfold A; positivity
  have hb₀ : 0 ≤ B := by unfold B; positivity
  calc
    _ = 2 * (d : ℝ) * (A ^ 2 + A * B + B ^ 2) := by unfold A B; ring
    _ ≤ 2 * ((d : ℝ) + 1) * ((5 * R) ^ 2 + 5 * R * (3 * R) + (3 * R) ^ 2) := by
      gcongr
      linarith
    _ = _ := by ring

/-- A common surface order bound for every shift in a fixed finite set. -/
theorem exists_box_shift_bound_on (S : Finset Site) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ u ∈ S, ∀ F : Site → ℝ,
      (∀ x, |F x| ≤ 1) →
      |(∑ x ∈ box R, F (x + u)) - (∑ x ∈ box R, F x)| ≤ C * (R : ℝ) ^ 2 := by
  obtain ⟨d, hS⟩ := (eventually_subset_box S).exists
  refine ⟨196 * ((d : ℝ) + 1), by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop d, eventually_ge_atTop 1] with R hd hR u hu F hF
  have h₀ : box R ⊆ box (R + d) := by
    intro x hx
    rw [box_mem_iff] at hx ⊢
    intro i
    have := hx i
    omega
  have h₁ : move u (box R) ⊆ box (R + d) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_map.mp hx
    change u + y ∈ box (R + d)
    rw [box_mem_iff] at hy ⊢
    intro i
    rw [Pi.add_apply]
    have := hy i
    have := (box_mem_iff _ _).mp (hS hu) i
    omega
  have he : (∑ x ∈ box R, F (x + u)) = ∑ x ∈ move u (box R), F x := by
    rw [move, Finset.sum_map]
    exact Finset.sum_congr rfl fun x _ => congrArg F (add_comm x u)
  rw [he]
  refine (abs_sub_le _ (∑ x ∈ box (R + d), F x) _).trans ?_
  rw [abs_sub_comm (∑ x ∈ move u (box R), F x)]
  have h := box_card_diff_le hd hR
  have he₁ := (abs_sum_box_sub_le h₁ (Finset.card_map _) hF).trans h
  have he₀ := (abs_sum_box_sub_le h₀ rfl hF).trans h
  exact (add_le_add he₁ he₀).trans_eq (by ring)

theorem exists_box_shift_bound (u : Site) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ R : ℕ in atTop, ∀ F : Site → ℝ,
      (∀ x, |F x| ≤ 1) →
      |(∑ x ∈ box R, F (x + u)) - (∑ x ∈ box R, F x)| ≤ C * (R : ℝ) ^ 2 := by
  simpa only [Finset.mem_singleton, forall_eq] using exists_box_shift_bound_on {u}

theorem tendsto_scaled_surface (C : ℝ) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ (-(5 : ℝ) / 2) * (C * (R : ℝ) ^ 2))
      atTop (𝓝 0) := by
  have h := ((tendsto_rpow_neg_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp
    tendsto_natCast_atTop_atTop).const_mul C
  rw [mul_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with R hR
  change C * (R : ℝ) ^ (-(1 / 2 : ℝ)) = _
  rw [mul_left_comm ((R : ℝ) ^ (-(5 : ℝ) / 2)) C,
    ← Real.rpow_natCast (R : ℝ) 2, ← Real.rpow_add (by positivity : 0 < (R : ℝ))]
  norm_num

/-- A single error tending to zero controls all bounded readings and shifts in S. -/
theorem exists_scaled_box_shift_control (S : Finset Site) :
    ∃ e : ℕ → ℝ, Tendsto e atTop (𝓝 0) ∧ ∀ᶠ R : ℕ in atTop, ∀ u ∈ S, ∀ F : Site → ℝ,
      (∀ x, |F x| ≤ 1) →
      |(R : ℝ) ^ (-(5 : ℝ) / 2) *
        ((∑ x ∈ box R, F (x + u)) - (∑ x ∈ box R, F x))| ≤ e R := by
  obtain ⟨C, _, h⟩ := exists_box_shift_bound_on S
  refine ⟨_, tendsto_scaled_surface C, ?_⟩
  filter_upwards [h] with R hR u hu F hF
  rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg R) _)]
  exact mul_le_mul_of_nonneg_left (hR u hu F hF) (by positivity)

theorem tendsto_scaled_box_shift (u : Site) (F : ℕ → Site → ℝ) (hF : ∀ R x, |F R x| ≤ 1) :
    Tendsto (fun R : ℕ => (R : ℝ) ^ (-(5 : ℝ) / 2) *
      ((∑ x ∈ box R, F R (x + u)) - (∑ x ∈ box R, F R x))) atTop (𝓝 0) := by
  obtain ⟨e, he, h⟩ := exists_scaled_box_shift_control {u}
  refine squeeze_zero_norm' ?_ he
  filter_upwards [h] with R hR
  rw [Real.norm_eq_abs]
  exact hR u (Finset.mem_singleton_self _) (F R) (hF R)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
