module

public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick.Reading
public import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic

/-! Growth of the sign averages and of the open paths in the amplitudes. Both are
at most of the order of `exp (∑ κ x r x² / 2)` with `κ x = ∑ y, J x y`, up to an
arbitrarily small change of `κ`, continuity/real-wick.md, lines 89–90. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick

open Function MeasureTheory Set

variable {V : Type*} [Fintype V]

/-- The Gaussian of the amplitudes. -/
def bell (κ r : V → ℝ) : ℝ := Real.exp (∑ x, κ x * r x ^ 2 / 2)

/-- Continuous functions of Gaussian growth with rate `κ` up to small changes. -/
def Tame (κ : V → ℝ) (f : (V → ℝ) → ℝ) : Prop :=
  Continuous f ∧ ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 ≤ C ∧ ∀ r, |f r| ≤ C * bell (fun x => κ x + ε) r

theorem bell_pos (κ r : V → ℝ) : 0 < bell κ r := Real.exp_pos _

theorem bell_mono {κ κ' : V → ℝ} (h : ∀ x, κ x ≤ κ' x) (r : V → ℝ) : bell κ r ≤ bell κ' r :=
  Real.exp_le_exp.mpr (Finset.sum_le_sum fun x _ => div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (h x) (sq_nonneg _)) zero_le_two)

theorem bell_add (κ κ' r : V → ℝ) : bell (fun x => κ x + κ' x) r = bell κ r * bell κ' r := by
  rw [bell, bell, bell, ← Real.exp_add, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun x _ => by ring

theorem continuous_bell (κ : V → ℝ) : Continuous (bell κ) := by
  unfold bell
  fun_prop

namespace Tame

variable {κ : V → ℝ} {f g : (V → ℝ) → ℝ}

theorem add (hf : Tame κ f) (hg : Tame κ g) : Tame κ fun r => f r + g r := by
  refine ⟨hf.1.add hg.1, fun ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 ε hε
  obtain ⟨C', hC', h'⟩ := hg.2 ε hε
  refine ⟨C + C', by positivity, fun r => ?_⟩
  rw [add_mul]
  exact (abs_add_le _ _).trans (add_le_add (h r) (h' r))

theorem const_mul (hf : Tame κ f) (c : ℝ) : Tame κ fun r => c * f r := by
  refine ⟨continuous_const.mul hf.1, fun ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 ε hε
  refine ⟨|c| * C, by positivity, fun r => ?_⟩
  rw [abs_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (h r) (abs_nonneg c)

theorem const (hκ : ∀ x, 0 ≤ κ x) (c : ℝ) : Tame κ fun _ => c := by
  refine ⟨continuous_const, fun ε hε => ⟨|c|, abs_nonneg _, fun r => ?_⟩⟩
  refine le_mul_of_one_le_right (abs_nonneg c) (Real.one_le_exp ?_)
  exact Finset.sum_nonneg fun x _ => by have := hκ x; positivity

theorem sum {ι : Type*} (hκ : ∀ x, 0 ≤ κ x) (s : Finset ι) {f : ι → (V → ℝ) → ℝ}
    (hf : ∀ k ∈ s, Tame κ (f k)) : Tame κ fun r => ∑ k ∈ s, f k r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using const hκ 0
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun k hk => hf k (Finset.mem_insert_of_mem hk))

/-- A factor of one amplitude does not change the rate. -/
theorem coord_mul (hf : Tame κ f) (x : V) : Tame κ fun r => r x * f r := by
  refine ⟨(continuous_apply x).mul hf.1, fun ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 (ε / 2) (half_pos hε)
  refine ⟨(1 + 4 / ε) * C, by positivity, fun r => ?_⟩
  have h1 : |r x| ≤ (1 + 4 / ε) * bell (fun _ => ε / 2) r := by
    have h2 : ε / 2 * r x ^ 2 / 2 ≤ ∑ y, ε / 2 * r y ^ 2 / 2 :=
      Finset.single_le_sum (f := fun y => ε / 2 * r y ^ 2 / 2) (fun y _ => by positivity)
        (Finset.mem_univ x)
    have h3 : 1 + ε / 4 * r x ^ 2 ≤ bell (fun _ => ε / 2) r := by
      refine le_trans ?_ (Real.exp_le_exp.mpr h2)
      have := Real.add_one_le_exp (ε / 2 * r x ^ 2 / 2)
      linarith
    have h4 : |r x| ≤ 1 + r x ^ 2 := by
      rw [← sq_abs (r x)]
      nlinarith [sq_nonneg (|r x| - 1), abs_nonneg (r x)]
    have h5 : (1 + 4 / ε) * (1 + ε / 4 * r x ^ 2) = 1 + r x ^ 2 + (4 / ε + ε / 4 * r x ^ 2) := by
      field_simp
      ring
    have h6 : 0 ≤ 4 / ε + ε / 4 * r x ^ 2 := by positivity
    calc |r x| ≤ (1 + 4 / ε) * (1 + ε / 4 * r x ^ 2) := by linarith
      _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
  have h7 : bell (fun x => κ x + ε) r = bell (fun _ => ε / 2) r * bell (fun x => κ x + ε / 2) r := by
    rw [← bell_add]
    congr 1
    funext x
    ring
  rw [abs_mul, h7]
  calc |r x| * |f r| ≤ ((1 + 4 / ε) * bell (fun _ => ε / 2) r) *
        (C * bell (fun x => κ x + ε / 2) r) :=
        mul_le_mul h1 (h r) (abs_nonneg _) (by have := bell_pos (fun _ => ε / 2) r; positivity)
    _ = _ := by ring

theorem of_abs_le (hg : Tame κ g) (hf : Continuous f) (h : ∀ r, |f r| ≤ |g r|) : Tame κ f :=
  ⟨hf, fun ε hε => by
    obtain ⟨C, hC, h'⟩ := hg.2 ε hε
    exact ⟨C, hC, fun r => (h r).trans (h' r)⟩⟩

theorem prod_coord_mul (hf : Tame κ f) {ι : Type*} (s : Finset ι) (x : ι → V) (k : ℕ) :
    Tame κ fun r => (∏ i ∈ s, r (x i) ^ k) * f r := by
  classical
  have h (i : ι) {g : (V → ℝ) → ℝ} (hg : Tame κ g) : Tame κ fun r => r (x i) ^ k * g r := by
    induction k with
    | zero => simpa using hg
    | succ k ih =>
      have := ih.coord_mul (x i)
      simpa only [pow_succ', mul_assoc] using this
  induction s using Finset.induction_on with
  | empty => simpa using hf
  | insert a s ha ih =>
    simp only [Finset.prod_insert ha, mul_assoc]
    exact h a ih

variable [DecidableEq V]

/-- An integral over one amplitude does not change the rate. -/
theorem flux_tame (hκ : ∀ x, 0 ≤ κ x) (hf : Tame κ f) (i : V) :
    Tame κ fun r => ∫ t in (0:ℝ)..r i, f (update r i t) := by
  have hc : Continuous fun r : V → ℝ => ∫ t in (0:ℝ)..r i, f (update r i t) := by
    have h : Continuous (uncurry fun (r : V → ℝ) (t : ℝ) => f (update r i t)) :=
      hf.1.comp (continuous_fst.update i continuous_snd)
    exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous h
      (continuous_apply i)
  refine ⟨hc, fun ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := ((const (κ := fun _ : V => (0:ℝ)) (fun _ => le_rfl) 1).coord_mul i).2
    (ε / 2) (half_pos hε)
  obtain ⟨C', hC', h'⟩ := hf.2 (ε / 2) (half_pos hε)
  refine ⟨C * C', by positivity, fun r => ?_⟩
  have h1 : |∫ t in (0:ℝ)..r i, f (update r i t)| ≤
      C' * bell (fun x => κ x + ε / 2) r * |r i - 0| := by
    refine intervalIntegral.norm_integral_le_of_norm_le_const
      (f := fun t => f (update r i t)) fun t ht => ?_
    rw [Real.norm_eq_abs]
    refine (h' _).trans ?_
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (Finset.sum_le_sum fun x _ => ?_)) hC'
    have ht' : |t| ≤ |r i| := by
      rcases le_total 0 (r i) with h | h
      · rw [uIoc_of_le h] at ht
        rw [abs_of_pos ht.1, abs_of_nonneg h]
        exact ht.2
      · rw [uIoc_of_ge h] at ht
        rw [abs_of_nonpos ht.2, abs_of_nonpos h]
        linarith [ht.1]
    by_cases hx : x = i
    · subst hx
      rw [update_self]
      have := hκ x
      have := sq_le_sq.mpr ht'
      gcongr
    · rw [update_of_ne hx]
  rw [sub_zero] at h1
  have h2 := h r
  simp only [mul_one, zero_add] at h2
  have h3 : bell (fun x => κ x + ε) r = bell (fun _ => ε / 2) r * bell (fun x => κ x + ε / 2) r := by
    rw [← bell_add]
    congr 1
    funext x
    ring
  rw [h3]
  have h4 := bell_pos (fun x => κ x + ε / 2) r
  calc _ ≤ C' * bell (fun x => κ x + ε / 2) r * |r i| := h1
    _ ≤ C' * bell (fun x => κ x + ε / 2) r * (C * bell (fun _ => ε / 2) r) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    _ = _ := by ring

omit [DecidableEq V] in
/-- Functions of small rate are integrable against a Gaussian. -/
theorem integrable (hf : Tame κ f) {d : V → ℝ} (hd : ∀ x, κ x < d x) :
    Integrable fun r => bell (fun x => -d x) r * f r := by
  have hgap : ∃ ε : ℝ, 0 < ε ∧ ∀ x, κ x + ε < d x := by
    rcases isEmpty_or_nonempty V with hV | hV
    · exact ⟨1, one_pos, fun x => hV.elim x⟩
    obtain ⟨x₀, hx₀⟩ := Finite.exists_min fun x => d x - κ x
    have := hd x₀
    exact ⟨(d x₀ - κ x₀) / 2, by linarith, fun x => by linarith [hx₀ x]⟩
  obtain ⟨ε, hε, hgap⟩ := hgap
  obtain ⟨C, hC, h⟩ := hf.2 ε hε
  have h1 : Integrable fun r : V → ℝ => ∏ x, Real.exp (-((d x - (κ x + ε)) / 2) * r x ^ 2) :=
    Integrable.fintype_prod (f := fun x (t : ℝ) => Real.exp (-((d x - (κ x + ε)) / 2) * t ^ 2))
      fun x => integrable_exp_neg_mul_sq (by linarith [hgap x])
  refine (h1.const_mul C).mono' ((continuous_bell _).mul hf.1).aestronglyMeasurable
    (.of_forall fun r => ?_)
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos (bell_pos _ _), ← Real.exp_sum]
  refine (mul_le_mul_of_nonneg_left (h r) (bell_pos _ _).le).trans (le_of_eq ?_)
  rw [mul_left_comm, ← bell_add, bell]
  congr 2
  exact Finset.sum_congr rfl fun x _ => by ring

end Tame

section Average

variable [DecidableEq V] {J : V → V → ℝ}

/-- The row sums of the coupling. -/
def rate (J : V → V → ℝ) (x : V) : ℝ := ∑ y, J x y

omit [DecidableEq V] in
theorem rate_nonneg (hJ0 : ∀ x y, 0 ≤ J x y) (x : V) : 0 ≤ rate J x :=
  Finset.sum_nonneg fun y _ => hJ0 x y

omit [DecidableEq V] in
theorem energy_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (ξ : V → ℝ) :
    energy J ξ ≤ ∑ x, rate J x * ξ x ^ 2 / 2 := by
  have h1 : ∑ x, ∑ y, J x y * (ξ x * ξ y) ≤
      ∑ x, ∑ y, (J x y * ξ x ^ 2 / 2 + J x y * ξ y ^ 2 / 2) :=
    Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => by
      nlinarith [mul_nonneg (hJ0 x y) (sq_nonneg (ξ x - ξ y))]
  have h2 : ∑ x, ∑ y, J x y * ξ y ^ 2 / 2 = ∑ x, ∑ y, J x y * ξ x ^ 2 / 2 := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by rw [hJ]
  simp only [Finset.sum_add_distrib] at h1
  rw [h2] at h1
  have h3 : ∑ x, ∑ y, J x y * ξ x ^ 2 / 2 = ∑ x, rate J x * ξ x ^ 2 / 2 :=
    Finset.sum_congr rfl fun x _ => by
      rw [rate, Finset.sum_mul, Finset.sum_div]
  rw [h3] at h1
  rw [energy]
  linarith

omit [Fintype V] [DecidableEq V] in
theorem signed_sq (s : V → ℤˣ) (r : V → ℝ) (x : V) : signed s r x ^ 2 = r x ^ 2 := by
  have := sq_sign s x
  simp only [signed]
  calc _ = (((s x : ℤ) : ℝ) * ((s x : ℤ) : ℝ)) * r x ^ 2 := by ring
    _ = _ := by rw [this, one_mul]

omit [DecidableEq V] in
theorem bell_signed (κ : V → ℝ) (s : V → ℤˣ) (r : V → ℝ) : bell κ (signed s r) = bell κ r := by
  simp only [bell, signed_sq]

theorem tame_average (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) {f : (V → ℝ) → ℝ}
    (hf : Tame (fun _ => 0) f) : Tame (rate J) (average J f) := by
  refine ⟨continuous_average hf.1, fun ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 ε hε
  refine ⟨C, hC, fun r => ?_⟩
  have hs : ∀ s : V → ℤˣ, |f (signed s r) * Real.exp (energy J (signed s r))| ≤
      C * bell (fun x => rate J x + ε) r := by
    intro s
    rw [abs_mul, Real.abs_exp]
    have h1 : Real.exp (energy J (signed s r)) ≤ bell (rate J) r := by
      rw [← bell_signed (rate J) s r]
      exact Real.exp_le_exp.mpr (energy_le hJ hJ0 _)
    have h2 := h (signed s r)
    rw [bell_signed] at h2
    simp only [zero_add] at h2
    refine (mul_le_mul h2 h1 (Real.exp_pos _).le (by have := bell_pos (fun _ => ε) r; positivity)).trans_eq ?_
    rw [bell_add]
    ring
  rw [average, abs_div, abs_of_pos (by positivity : (0:ℝ) < 2 ^ Fintype.card V),
    div_le_iff₀ (by positivity)]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun s _ => hs s).trans_eq ?_)
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_pi, Finset.prod_const,
    Finset.card_univ, Fintype.card_units_int]
  push_cast
  ring

theorem tame_pair (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (i j : V) :
    Tame (rate J) (pair J i j) := by
  refine tame_average hJ hJ0 ?_
  simpa using ((Tame.const (fun _ => le_rfl) 1).coord_mul j).coord_mul i

/-- Each connection of four legs is at most the fourth moment. -/
theorem tame_four (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (i k j l : V) :
    Tame (rate J) (four J i k j l) := by
  have h : Tame (rate J) (average J fun ξ => ξ i * (ξ j * (ξ k * ξ l))) := by
    refine tame_average hJ hJ0 ?_
    simpa using ((((Tame.const (fun _ => le_rfl) 1).coord_mul l).coord_mul k).coord_mul j).coord_mul i
  refine h.of_abs_le (continuous_four i k j l) fun r => ?_
  have h1 := four_nonneg hJ hJ0 i j k l r
  have h2 := four_nonneg hJ hJ0 i k j l r
  have h3 := four_nonneg hJ hJ0 i l j k r
  rw [average_four hJ, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
  linarith

end Average

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Large.Wick
end
