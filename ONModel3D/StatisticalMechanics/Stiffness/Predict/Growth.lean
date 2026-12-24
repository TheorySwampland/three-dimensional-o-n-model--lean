module

public import ONModel3D.StatisticalMechanics.Stiffness.Predict.Model
import Mathlib.Tactic

/-! Growth of the shells and of the marked open paths in the amplitudes,
continuity/real-wick.md, lines 89–90. The vector partition function is at most
the sign partition function times a monotone factor of smaller growth, and this
factor passes through every visit of a path. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict

open MeasureTheory Function Set FixedCenter.Large.Wick FixedCenter.Large.Radial
open LeeYang (prior)
open scoped InnerProductSpace

variable {V : Type*} [Fintype V] {N : ℕ+} {κ : V → ℝ} {f : (V → ℝ) → ℝ}

theorem tame_exp_abs (hf : Tame κ f) (x : V) (a : ℝ) : Tame κ fun r => Real.exp (a * |r x|) * f r := by
  refine ⟨(continuous_const.mul (continuous_apply x).abs).rexp.mul hf.1, fun ε hε => ?_⟩
  obtain ⟨C, hC, h⟩ := hf.2 (ε / 2) (half_pos hε)
  refine ⟨Real.exp (a ^ 2 / ε) * C, by positivity, fun r => ?_⟩
  have h1 : Real.exp (a * |r x|) ≤ Real.exp (a ^ 2 / ε) * bell (fun _ => ε / 2) r := by
    rw [bell, ← Real.exp_add]
    refine Real.exp_le_exp.mpr ?_
    have h2 : ε / 2 * r x ^ 2 / 2 ≤ ∑ y, ε / 2 * r y ^ 2 / 2 :=
      Finset.single_le_sum (f := fun y => ε / 2 * r y ^ 2 / 2) (fun y _ => by positivity)
        (Finset.mem_univ x)
    have h3 : 0 ≤ (a - ε / 2 * |r x|) ^ 2 / ε := by positivity
    have e : (a - ε / 2 * |r x|) ^ 2 / ε = a ^ 2 / ε + ε / 2 * r x ^ 2 / 2 - a * |r x| := by
      rw [← sq_abs (r x)]
      field_simp
      ring
    linarith
  have h7 : bell (fun x => κ x + ε) r = bell (fun _ => ε / 2) r * bell (fun x => κ x + ε / 2) r := by
    rw [← bell_add]
    congr 1
    funext x
    ring
  rw [abs_mul, Real.abs_exp, h7]
  calc _ ≤ (Real.exp (a ^ 2 / ε) * bell (fun _ => ε / 2) r) *
        (C * bell (fun x => κ x + ε / 2) r) :=
        mul_le_mul h1 (h r) (abs_nonneg _) (mul_nonneg (Real.exp_pos _).le (bell_pos _ r).le)
    _ = _ := by ring

theorem tame_radial (hf : Tame κ f) (x : V) (n : ℕ) : Tame κ fun r => |r x| ^ n * f r := by
  have h := hf.prod_coord_mul ({x} : Finset V) id n
  simp only [Finset.prod_singleton, id] at h
  refine h.of_abs_le (((continuous_apply x).abs.pow n).mul hf.1) fun r => ?_
  simp only [abs_mul, abs_pow, abs_abs, le_refl]

/-- A monotone factor of small growth. -/
def slack (N : ℕ+) (a : V → ℝ) (r : V → ℝ) : ℝ :=
  radius N r * Real.exp (∑ x, a x * |r x|)

theorem slack_nonneg (a r : V → ℝ) : 0 ≤ slack N a r := mul_nonneg (radius_nonneg r) (Real.exp_pos _).le

theorem continuous_slack (a : V → ℝ) : Continuous (slack (N := N) a) :=
  continuous_radius.mul (continuous_finsetSum _ fun x _ =>
    continuous_const.mul (continuous_apply x).abs).rexp

theorem tame_slack (hf : Tame κ f) (a : V → ℝ) : Tame κ fun r => slack N a r * f r := by
  classical
  have h1 (S : Finset V) : Tame κ fun r => Real.exp (∑ x ∈ S, a x * |r x|) * f r := by
    induction S using Finset.induction_on with
    | empty => simpa using hf
    | insert x S hx ih =>
      simp only [Finset.sum_insert hx, Real.exp_add, mul_assoc]
      exact tame_exp_abs ih x (a x)
  have h2 (S : Finset V) {g : (V → ℝ) → ℝ} (hg : Tame κ g) :
      Tame κ fun r => (∏ x ∈ S, radial N (r x)) * g r := by
    induction S using Finset.induction_on with
    | empty => simpa using hg
    | insert x S hx ih =>
      simp only [Finset.prod_insert hx, mul_assoc]
      exact tame_radial ih x _
  simpa only [slack, radius, mul_assoc] using h2 Finset.univ (h1 Finset.univ)

theorem slack_mono {a : V → ℝ} (ha : ∀ x, 0 ≤ a x) {r r' : V → ℝ} (h : ∀ x, |r x| ≤ |r' x|) :
    slack N a r ≤ slack N a r' :=
  mul_le_mul (Finset.prod_le_prod₀ (fun _ _ => radial_nonneg _) fun x _ =>
      pow_le_pow_left₀ (abs_nonneg _) (h x) _)
    (Real.exp_le_exp.mpr (Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x) (ha x)))
    (Real.exp_pos _).le (radius_nonneg r')

variable [DecidableEq V] {J : V → V → ℝ} {h : V → SpinSpace N}

omit [DecidableEq V] in
/-- The vector action in terms of the amplitudes. -/
theorem action_le (hJ0 : ∀ x y, 0 ≤ J x y) (r : V → ℝ) (σ : V → Spin N) :
    action J h (joined (r, σ)) ≤ energy J (fun x => |r x|) + ∑ x, ‖h x‖ * |r x| := by
  refine add_le_add (div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ =>
    Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left ?_ (hJ0 x z)) zero_le_two)
      (Finset.sum_le_sum fun x _ => ?_)
  · refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_joined, norm_joined]
  · refine (real_inner_le_norm _ _).trans_eq ?_
    rw [norm_joined]

theorem vacuum_le (hJ0 : ∀ x y, 0 ≤ J x y) (r : V → ℝ) : vacuum J h r ≤
    2 ^ Fintype.card V * slack N (fun x => ‖h x‖) r * partition J r := by
  have h1 : total J h (fun _ => 1) r ≤
      Real.exp (∑ x, ‖h x‖ * |r x|) * Real.exp (energy J fun x => |r x|) := by
    rw [← Real.exp_add, add_comm]
    have := integral_mono (integrable_total (J := J) (h := h) (f := fun _ => 1) continuous_const r)
      (integrable_const (Real.exp (energy J (fun x => |r x|) + ∑ x, ‖h x‖ * |r x|)))
      fun σ => by
        dsimp only
        rw [one_mul]
        exact Real.exp_le_exp.mpr (action_le hJ0 r σ)
    rw [integral_const, probReal_univ, one_smul] at this
    exact this
  have h2 : Real.exp (energy J fun x => |r x|) ≤ 2 ^ Fintype.card V * partition J r := by
    let s : V → ℤˣ := fun x => if 0 ≤ r x then 1 else -1
    have hs : signed s r = fun x => |r x| := by
      funext x
      by_cases hx : 0 ≤ r x
      · simp [signed, s, hx, abs_of_nonneg hx]
      · simp [signed, s, hx, abs_of_neg (not_le.mp hx)]
    rw [partition, FixedCenter.Large.Wick.average, mul_div_cancel₀ _ (by positivity), ← hs]
    simp only [one_mul]
    exact Finset.single_le_sum (f := fun s : V → ℤˣ => Real.exp (energy J (signed s r)))
      (fun _ _ => (Real.exp_pos _).le) (Finset.mem_univ s)
  calc vacuum J h r ≤ radius N r * (Real.exp (∑ x, ‖h x‖ * |r x|) *
        (2 ^ Fintype.card V * partition J r)) :=
        mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le))
          (radius_nonneg r)
    _ = _ := by rw [slack]; ring

omit [Fintype V] in
/-- A bound at all smaller amplitudes passes through one visit. -/
theorem sweep_mono_of_le {f g : (V → ℝ) → ℝ} (hf : Continuous f) (hg : Continuous g) (i : V)
    (r : V → ℝ) (h : ∀ t, |t| ≤ |r i| → f (update r i t) ≤ g (update r i t)) :
    sweep i f r ≤ sweep i g r := by
  have hi {f : (V → ℝ) → ℝ} (hf : Continuous f) (a b : ℝ) :
      IntervalIntegrable (fun t => f (update r i t)) volume a b :=
    (hf.comp (continuous_line i r)).intervalIntegrable _ _
  rcases le_total 0 (r i) with hr | hr
  · refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_on hr (hi hf _ _) (hi hg _ _)
      fun t ht => h t ?_) hr
    rw [abs_of_nonneg ht.1, abs_of_nonneg hr]
    exact ht.2
  · have h1 := intervalIntegral.integral_mono_on hr (hi hf _ _) (hi hg _ _) fun t ht => h t (by
      rw [abs_of_nonpos ht.2, abs_of_nonpos hr]
      linarith [ht.1])
    rw [sweep, sweep, intervalIntegral.integral_symm, intervalIntegral.integral_symm (r i) 0]
    have := mul_le_mul_of_nonneg_left h1 (neg_nonneg.mpr hr)
    linarith

omit [Fintype V] in
theorem abs_update_le {r : V → ℝ} {i : V} {t : ℝ} (ht : |t| ≤ |r i|) (x : V) :
    |update r i t x| ≤ |r x| := by
  by_cases hx : x = i
  · subst hx
    simpa using ht
  · simp [hx]

theorem openPath_le (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y) (i j : V) (r : V → ℝ) :
    openPath J h i j r ≤ 2 ^ Fintype.card V * slack N (fun x => ‖h x‖) r * pair J i j r := by
  set c : ℝ := 2 ^ Fintype.card V
  have hc : 0 ≤ c := by positivity
  let s := slack N (fun x => ‖h x‖)
  have hs : ∀ {r r' : V → ℝ}, (∀ x, |r x| ≤ |r' x|) → s r ≤ s r' :=
    fun h => slack_mono (fun _ => norm_nonneg _) h
  let g : V → (V → ℝ) → ℝ := fun x => if x = j then partition J else 0
  have hg (x) : Continuous (g x) := continuous_source continuous_partition j x
  have hg0 (x) (r : V → ℝ) : 0 ≤ g x r := by
    simp only [g]
    rw [source_apply]
    split_ifs
    exacts [(FixedCenter.Large.Wick.partition_pos r).le, le_rfl]
  have hw0 (n : ℕ) (x : V) (r : V → ℝ) : 0 ≤ walk J g n x r := by
    induction n generalizing x r with
    | zero => exact sweep_nonneg x (hg0 x) r
    | succ n ih => exact sweep_nonneg x (fun q => Finset.sum_nonneg fun y _ =>
        mul_nonneg (hJ0 x y) (ih y q)) r
  have hv (r : V → ℝ) (i : V) {f k : (V → ℝ) → ℝ} (hf : Continuous f) (hk : Continuous k)
      (hk0 : ∀ r, 0 ≤ k r) (hfk : ∀ r, f r ≤ c * s r * k r) :
      sweep i f r ≤ c * s r * sweep i k r := by
    refine (sweep_mono_of_le hf (continuous_const.mul hk) i r fun t ht => (hfk _).trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs (abs_update_le ht)) hc)
        (hk0 _))).trans_eq ?_
    exact congrFun (sweep_const_mul i (c * s r) k) r
  have hw (n : ℕ) : ∀ (i : V) (r : V → ℝ), walk J (Mark.pin (vacuum J h) j) n i r ≤
      c * s r * walk J g n i r := by
    induction n with
    | zero =>
      intro i r
      refine hv r i (continuous_pin_vacuum j i) (hg i) (hg0 i) fun r => ?_
      simp only [Mark.pin, g]
      rw [source_apply]
      split_ifs
      · exact vacuum_le hJ0 r
      · simp
    | succ n ih =>
      intro i r
      refine hv r i (f := fun r => ∑ x, J i x * walk J (Mark.pin (vacuum J h) j) n x r)
        (k := fun r => ∑ x, J i x * walk J g n x r)
        (continuous_finsetSum _ fun x _ => continuous_const.mul
          (continuous_walk (continuous_pin_vacuum j) n x))
        (continuous_finsetSum _ fun x _ => continuous_const.mul (continuous_walk hg n x))
        (fun r => Finset.sum_nonneg fun x _ => mul_nonneg (hJ0 i x) (hw0 n x r)) fun r => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun x _ => ?_
      calc _ ≤ J i x * (c * s r * walk J g n x r) := mul_le_mul_of_nonneg_left (ih x r) (hJ0 i x)
        _ = _ := by ring
  rw [pair_eq_path hJ, openPath, path, path, ← tsum_mul_left]
  exact (summable_walk (continuous_pin_vacuum j) i r).tsum_le_tsum (fun n => hw n i r)
    ((summable_walk hg i r).mul_left _)

variable (hJ : ∀ x y, J x y = J y x) (hJ0 : ∀ x y, 0 ≤ J x y)
include hJ hJ0

theorem tame_vacuum : Tame (rate J) (vacuum J h) := by
  have h1 : Tame (rate J) (partition J) := tame_average hJ hJ0 (Tame.const (fun _ => le_rfl) 1)
  refine ((tame_slack (N := N) h1 fun x => ‖h x‖).const_mul (2 ^ Fintype.card V)).of_abs_le
    continuous_vacuum fun r => ?_
  rw [abs_of_nonneg (vacuum_nonneg r)]
  exact ((vacuum_le hJ0 r).trans_eq (mul_assoc _ _ _)).trans (le_abs_self _)

theorem tame_openPath (i j : V) : Tame (rate J) (openPath J h i j) := by
  refine ((tame_slack (N := N) (tame_pair hJ hJ0 i j) fun x => ‖h x‖).const_mul
    (2 ^ Fintype.card V)).of_abs_le (continuous_openPath i j) fun r => ?_
  rw [abs_of_nonneg (openPath_nonneg hJ0 i j r)]
  exact ((openPath_le hJ hJ0 i j r).trans_eq (mul_assoc _ _ _)).trans (le_abs_self _)

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Predict
end
