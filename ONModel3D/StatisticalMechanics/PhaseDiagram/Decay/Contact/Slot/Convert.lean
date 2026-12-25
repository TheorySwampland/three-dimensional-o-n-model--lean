module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot.Open
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path.Solve

/-! The open paths over the amplitudes as chains over the squared radii which are left.
With `q = r ^ 2` a stay of the amplitude is a stay of the actual time, and the factor
`∏ x, r x` turns one equation into the other. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot

open Filter MeasureTheory Function
open FixedCenter.Large.Wick
open QuantumFieldTheory.SpinField.NonGaussian
open _root_.QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Path
  (Inside Good carry rest rest_eq carry_step solve vanish trace)
open scoped Topology

variable {V : Type} [Fintype V] [DecidableEq V] {J : V → V → ℝ} {g : V → (V → ℝ) → ℝ}

theorem prod_update (F : ℝ → ℝ) (r : V → ℝ) (i : V) (t : ℝ) :
    ∏ x, F (update r i t x) = (∏ x ∈ Finset.univ.erase i, F (r x)) * F t := by
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i), update_self, mul_comm]
  congr 1
  exact Finset.prod_congr rfl fun x hx => by rw [update_of_ne (Finset.ne_of_mem_erase hx)]

/-- One stay keeps the product of the amplitudes. -/
theorem sweep_prod {F : (V → ℝ) → ℝ} {k B : ℝ} (hk : 0 < k) (hB : 0 ≤ B)
    (h : ∀ r : V → ℝ, (∀ x, |r x| ≤ 1) →
      |F r| ≤ B * ∏ x, (|r x| * Real.exp (k * r x ^ 2 / 2))) (i : V) {r : V → ℝ}
    (hr : ∀ x, |r x| ≤ 1) :
    |sweep i F r| ≤ B / k * ∏ x, (|r x| * Real.exp (k * r x ^ 2 / 2)) := by
  set E := ∏ x ∈ Finset.univ.erase i, (|r x| * Real.exp (k * r x ^ 2 / 2)) with hE
  have hE0 : 0 ≤ E := Finset.prod_nonneg fun x _ => by positivity
  have hcont : Continuous fun t : ℝ => B * E * (|t| * Real.exp (k * t ^ 2 / 2)) := by fun_prop
  have h1 : |∫ t in (0:ℝ)..r i, F (update r i t)| ≤
      |∫ t in (0:ℝ)..r i, B * E * (|t| * Real.exp (k * t ^ 2 / 2))| := by
    refine intervalIntegral.norm_integral_le_abs_of_norm_le (μ := volume)
      (f := fun t => F (update r i t)) ?_ (hcont.intervalIntegrable _ _)
    refine (ae_restrict_mem measurableSet_uIoc).mono fun t ht => ?_
    have h2 : |t| ≤ |r i| := by
      rcases le_total 0 (r i) with h0 | h0
      · rw [Set.uIoc_of_le h0] at ht
        rw [abs_of_pos ht.1, abs_of_nonneg h0]; exact ht.2
      · rw [Set.uIoc_of_ge h0] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h0]; linarith [ht.1]
    have h3 := h (update r i t) fun x => by
      rcases eq_or_ne x i with rfl | hx
      · rw [update_self]; exact h2.trans (hr x)
      · rw [update_of_ne hx]; exact hr x
    rw [prod_update (fun s => |s| * Real.exp (k * s ^ 2 / 2)), ← hE] at h3
    rw [Real.norm_eq_abs, mul_assoc]
    exact h3
  have h4 (a : ℝ) (ha : 0 ≤ a) : ∫ t in (0:ℝ)..a, |t| * Real.exp (k * t ^ 2 / 2) =
      1 / k * (Real.exp (k * a ^ 2 / 2) - 1) := by
    have hd (t : ℝ) : HasDerivAt (fun t : ℝ => 1 / k * Real.exp (k * t ^ 2 / 2))
        (t * Real.exp (k * t ^ 2 / 2)) t := by
      have h5 : HasDerivAt (fun t : ℝ => k * t ^ 2 / 2) (k * t) t := by
        have := ((hasDerivAt_pow 2 t).const_mul k).div_const 2
        refine this.congr_deriv ?_
        push_cast; ring
      refine (h5.exp.const_mul (1 / k)).congr_deriv ?_
      field_simp
    have h6 : ∫ t in (0:ℝ)..a, |t| * Real.exp (k * t ^ 2 / 2) =
        ∫ t in (0:ℝ)..a, t * Real.exp (k * t ^ 2 / 2) :=
      intervalIntegral.integral_congr fun t ht => by
        rw [Set.uIcc_of_le ha] at ht
        simp only [abs_of_nonneg ht.1]
    rw [h6, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t)
      ((by fun_prop : Continuous fun t : ℝ => t * Real.exp (k * t ^ 2 / 2)).intervalIntegrable _ _)]
    simp
    ring
  have h7 : |∫ t in (0:ℝ)..r i, |t| * Real.exp (k * t ^ 2 / 2)| =
      1 / k * (Real.exp (k * r i ^ 2 / 2) - 1) := by
    have hp (a : ℝ) : 0 ≤ 1 / k * (Real.exp (k * a ^ 2 / 2) - 1) :=
      mul_nonneg (by positivity) (sub_nonneg.mpr (Real.one_le_exp (by positivity)))
    rcases le_total 0 (r i) with h0 | h0
    · rw [h4 _ h0, abs_of_nonneg (hp _)]
    · have h5 := intervalIntegral.integral_comp_neg (a := 0) (b := r i)
        (fun t : ℝ => |t| * Real.exp (k * t ^ 2 / 2))
      simp only [abs_neg, neg_sq, neg_zero] at h5
      rw [h5, intervalIntegral.integral_symm, abs_neg, h4 _ (neg_nonneg.mpr h0), neg_sq,
        abs_of_nonneg (hp _)]
  have h8 : ∏ x, (|r x| * Real.exp (k * r x ^ 2 / 2)) =
      E * (|r i| * Real.exp (k * r i ^ 2 / 2)) := by
    have := prod_update (fun s => |s| * Real.exp (k * s ^ 2 / 2)) r i (r i)
    rwa [update_eq_self] at this
  rw [sweep, abs_mul, h8]
  rw [intervalIntegral.integral_const_mul, abs_mul, h7, abs_of_nonneg (by positivity : 0 ≤ B * E)] at h1
  calc _ ≤ |r i| * (B * E * (1 / k * (Real.exp (k * r i ^ 2 / 2) - 1))) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ ≤ |r i| * (B * E * (1 / k * Real.exp (k * r i ^ 2 / 2))) := by gcongr; linarith
    _ = _ := by ring

/-- Open paths of a source which vanishes with every amplitude vanish as well. -/
theorem exists_path_prod (hJ0 : ∀ x y, 0 ≤ J x y) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ i, ∀ r : V → ℝ, (∀ x, |r x| ≤ 1) → |g i r| ≤ B * ∏ x, |r x|) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ i, ∀ r : V → ℝ, (∀ x, |r x| ≤ 1) → |path J g i r| ≤ C * ∏ x, |r x| := by
  set k : ℝ := 2 * ∑ i, rate J i + 1 with hk'
  have hr0 := rate_nonneg hJ0
  have hk : 0 < k := by have := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hr0 i; linarith
  have hrk (i : V) : rate J i ≤ k / 2 := by
    have := Finset.single_le_sum (f := rate J) (fun i _ => hr0 i) (Finset.mem_univ i)
    linarith
  let M (r : V → ℝ) : ℝ := ∏ x, (|r x| * Real.exp (k * r x ^ 2 / 2))
  have hM0 (r : V → ℝ) : 0 ≤ M r := Finset.prod_nonneg fun x _ => by positivity
  have hw (n : ℕ) : ∀ (i : V) (r : V → ℝ), (∀ x, |r x| ≤ 1) →
      |walk J g n i r| ≤ B * (1 / 2) ^ n / k * M r := by
    induction n with
    | zero =>
      refine fun i r hr => sweep_prod hk (by positivity) (fun r hr => (h i r hr).trans ?_) i hr
      rw [pow_zero, mul_one]
      refine mul_le_mul_of_nonneg_left (Finset.prod_le_prod₀ (fun x _ => abs_nonneg _) fun x _ => ?_) hB
      exact le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_exp (by positivity))
    | succ n ih =>
      refine fun i r hr => sweep_prod (F := fun r => ∑ x, J i x * walk J g n x r)
        (B := B * (1 / 2) ^ (n + 1)) hk (by positivity) (fun r hr => ?_) i hr
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ x, J i x * (B * (1 / 2) ^ n / k * M r) := Finset.sum_le_sum fun x _ => by
            rw [abs_mul, abs_of_nonneg (hJ0 i x)]
            exact mul_le_mul_of_nonneg_left (ih x r hr) (hJ0 i x)
        _ = rate J i * (B * (1 / 2) ^ n / k * M r) := by rw [← Finset.sum_mul, rate]
        _ ≤ k / 2 * (B * (1 / 2) ^ n / k * M r) :=
            mul_le_mul_of_nonneg_right (hrk i) (mul_nonneg (by positivity) (hM0 r))
        _ = _ := by rw [pow_succ]; field_simp; rfl
  refine ⟨2 * B / k * Real.exp (Fintype.card V * (k / 2)), by positivity, fun i r hr => ?_⟩
  have hs : HasSum (fun n : ℕ => B * (1 / 2) ^ n / k * M r) (2 * B / k * M r) := by
    convert (hasSum_geometric_two.mul_left (B / k)).mul_right (M r) using 1
    · funext n; ring
    · ring
  have h1 : |path J g i r| ≤ 2 * B / k * M r := by
    change ‖∑' n, walk J g n i r‖ ≤ _
    exact tsum_of_norm_bounded hs fun n => hw n i r hr
  refine h1.trans ?_
  have h2 : M r ≤ (∏ x, |r x|) * Real.exp (Fintype.card V * (k / 2)) := by
    simp only [M]
    rw [Finset.prod_mul_distrib, ← Real.exp_sum]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_)
      (Finset.prod_nonneg fun x _ => abs_nonneg _)
    refine (Finset.sum_le_card_nsmul _ _ (k / 2) fun x _ => ?_).trans_eq (by
      rw [nsmul_eq_mul, Finset.card_univ])
    have : r x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (hr x)
    nlinarith
  calc _ ≤ 2 * B / k * ((∏ x, |r x|) * Real.exp (Fintype.card V * (k / 2))) :=
        mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Slot
