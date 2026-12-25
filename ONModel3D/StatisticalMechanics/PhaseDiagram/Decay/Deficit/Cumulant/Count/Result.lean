module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count.Square

/-! The square sums of the scaled cumulants from the fourth order on, in a thin layer with one slot
in an interval, and with exceptional slots. The interface statements of module 五 of
research/phase-diagram/work/deficit.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count

open Finset MeasureTheory

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

/-- A common factor of the functions comes out of a joint cumulant. -/
theorem cumulant_scale {Ω ι : Type} [MeasurableSpace Ω] [DecidableEq ι] (μ : Measure Ω) (c : ℝ)
    (f : ι → Ω → ℝ) (B : Finset ι) :
    Tensor.cumulant (state μ) (fun i ω => f i ω / c) B =
      Tensor.cumulant (state μ) f B / c ^ #B := by
  rw [Tensor.cumulant, Tensor.cumulant, sum_div]
  refine sum_congr rfl fun π _ => ?_
  have h : ∏ A ∈ π.parts, state μ (fun ω => ∏ i ∈ A, f i ω / c) =
      (∏ A ∈ π.parts, state μ fun ω => ∏ i ∈ A, f i ω) / c ^ #B := by
    have h1 (A : Finset ι) : state μ (fun ω => ∏ i ∈ A, f i ω / c) =
        state μ (fun ω => ∏ i ∈ A, f i ω) / ∏ _i ∈ A, c := by
      simp only [state, prod_div_distrib]
      exact integral_div _ _
    rw [prod_congr rfl fun A _ => h1 A, prod_div_distrib, Table.Partition.prod_part π fun _ => c,
      prod_const]
  rw [h, mul_div_assoc]

/-- The scaled cumulant is the cumulant of the amplitudes in units of the root of `Y`. -/
theorem zero_eq (R : ℕ) (S : Finset Site) {r : ℕ} (x : Fin r → ↥S) :
    zero i j ν R S x = kernel i j ν (fun k => (x k).val) / √(unit i j ν R) ^ r := by
  have h := cumulant_scale ν.toMeasure √(unit i j ν R) (fun k => amp i j (x k).val)
    (univ : Finset (Fin r))
  rw [card_univ, Fintype.card_fin] at h
  exact h

theorem mem_slab {w : ℝ} {R : ℕ} {x : Site} (h : x ∈ slab 1 w R) :
    (∀ c, |(x c : ℝ)| ≤ R) ∧ 0 < x 0 ∧ (x 0 : ℝ) ≤ w * R := by
  obtain ⟨h1, h2, h3, -⟩ := mem_filter.1 h
  refine ⟨fun c => ?_, h2, h3⟩
  have h4 := (mem_Icc.1 h1).1 c
  have h5 := (mem_Icc.1 h1).2 c
  rw [abs_le]
  constructor
  · exact_mod_cast h4
  · exact_mod_cast h5

open scoped Classical in
/-- The square sum over the tables with a property, as a sum over positions. -/
theorem square_le (S : Finset Site) (R r : ℕ) (hY : 0 < unit i j ν R) (p : (Fin r → ↥S) → Prop) {B : ℝ}
    (hB : ∀ X : Finset (Fin r → Site), (∀ x ∈ X, ∃ y : Fin r → ↥S, p y ∧ x = fun k => (y k).val) →
      ∑ x ∈ X, kernel i j ν x ^ 2 ≤ unit i j ν R ^ r * B) :
    Tensor.square (fun x : Fin r → ↥S => if p x then zero i j ν R S x else 0) ≤ √B := by
  refine Real.sqrt_le_sqrt ?_
  have hinj : Function.Injective fun (y : Fin r → ↥S) (k : Fin r) => (y k).val :=
    fun a b h => funext fun k => Subtype.ext (congrFun h k)
  have h1 := hB ((univ.filter p).image fun y k => (y k).val) fun x hx => by
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    exact ⟨y, (mem_filter.1 hy).2, rfl⟩
  rw [sum_image fun a _ b _ h => hinj h, sum_filter] at h1
  have h2 : ∑ x : Fin r → ↥S, (if p x then zero i j ν R S x else 0) ^ 2 =
      (∑ x : Fin r → ↥S, if p x then kernel i j ν (fun k => (x k).val) ^ 2 else 0) /
        unit i j ν R ^ r := by
    rw [sum_div]
    refine sum_congr rfl fun x _ => ?_
    split_ifs
    · rw [zero_eq, div_pow, ← pow_mul, mul_comm r 2, pow_mul, Real.sq_sqrt hY.le]
    · simp
  rw [h2, div_le_iff₀ (by positivity), mul_comm]
  exact h1

/-- The root of the constants. -/
theorem root_le {C : ℝ} {n₀ n r : ℕ} (hC : 1 ≤ C) (hn₀ : 1 ≤ n₀) (hr : 1 ≤ r) (hn : n = max n₀ r)
    (F : ℝ) : √(256 * (C * n) ^ (3006 * r) * F) ≤ (16 * C * n₀ * r) ^ ((1503:ℝ) * r) * √F := by
  have hnr : (n:ℝ) ≤ n₀ * r := by
    have : n ≤ n₀ * r := by rw [hn]; exact max_le (Nat.le_mul_of_pos_right _ hr) (Nat.le_mul_of_pos_left _ hn₀)
    exact_mod_cast this
  have hn₀' : (1:ℝ) ≤ n₀ := by exact_mod_cast hn₀
  have hr' : (1:ℝ) ≤ r := by exact_mod_cast hr
  have e : (16 * C * n₀ * r) ^ ((1503:ℝ) * r) = (16 * C * n₀ * r) ^ (1503 * r) := by
    rw [← Real.rpow_natCast]; push_cast; rfl
  rw [e, Real.sqrt_mul (by positivity)]
  refine mul_le_mul_of_nonneg_right (Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩) (Real.sqrt_nonneg _)
  rw [← pow_mul, show 1503 * r * 2 = 3006 * r by ring]
  calc 256 * (C * n) ^ (3006 * r) ≤ 16 ^ (3006 * r) * (C * n) ^ (3006 * r) := by
        gcongr
        calc (256:ℝ) = 16 ^ 2 := by norm_num
          _ ≤ _ := pow_le_pow_right₀ (by norm_num) (by omega)
    _ = (16 * (C * n)) ^ (3006 * r) := (mul_pow _ _ _).symm
    _ ≤ _ := by
        refine pow_le_pow_left₀ (by positivity) ?_ _
        have := mul_le_mul_of_nonneg_left hnr (by positivity : 0 ≤ 16 * C)
        linarith

theorem root_rpow {v p : ℝ} (hv : 0 ≤ v) : √(v ^ p) = v ^ (p / 2) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hv]; congr 1; ring

/-- The square sums in a thin layer with one slot in an interval. -/
theorem cumulant_square (h : Setting β ν i j) : CumulantSquare i j ν := by
  classical
  refine ⟨1/40000, by norm_num, 1503, 1/10^4, by norm_num, fun η hη hη1 C₀ => ?_⟩
  obtain ⟨n₀, C, hn₀, hC, hsq⟩ := kernel_square h (ρ := 1 + η) (by linarith)
    (by norm_num at hη1 ⊢; linarith) C₀
  have hn₀' : (1:ℝ) ≤ n₀ := by exact_mod_cast hn₀
  refine ⟨16 * C * n₀, by nlinarith, 1, fun R hR hrec w hw hw1 t u hu hu1 r hr a => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hu0 : 0 < u := lt_of_lt_of_le (by positivity) hu
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  have hY : 0 < unit i j ν R := by unfold unit; positivity
  have h1 := square_le (i := i) (j := j) (ν := ν) (slab 1 w R) R r hY
    (fun x => x a ∈ band (slab 1 w R) t u R)
    (B := 256 * (C * (max n₀ r : ℕ)) ^ (3006 * r) *
      (w ^ (thin (Fin r) ∅ / 10) * u ^ (1/20000 : ℝ))) fun X hX => by
      have h2 := hsq (max n₀ r) (le_max_left _ _) R hR hrec (Fin r) (by simpa using hr) (by simp) ∅ a t
        w u hw hu X (fun x hx k => by
          obtain ⟨y, -, rfl⟩ := hX x hx
          exact (mem_slab (y k).2).1) (fun x hx k _ => by
          obtain ⟨y, -, rfl⟩ := hX x hx
          exact (mem_slab (y k).2).2) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := hX x hx
          exact ⟨by exact_mod_cast hy.1, hy.2⟩
      rw [Fintype.card_fin] at h2
      refine h2.trans_eq ?_
      ring
  have e : Tensor.restrict a (band (slab 1 w R) t u R) (zero i j ν R (slab 1 w R)) =
      fun x => if x a ∈ band (slab 1 w R) t u R then zero i j ν R (slab 1 w R) x else 0 := by
    funext x; rw [Tensor.restrict]
  rw [e]
  refine h1.trans ((root_le hC hn₀ (by omega) rfl _).trans ?_)
  rw [mul_assoc _ (w ^ _)]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [Real.sqrt_mul (by positivity), root_rpow hw0.le, root_rpow hu0.le]
  have hr' : (4:ℝ) ≤ r := by exact_mod_cast hr
  refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hw0 hw1 ?_) (le_of_eq ?_) (by positivity)
    (by positivity)
  · have : (Fintype.card (Fin r) : ℝ) / 8 - 3 * #(∅ : Finset (Fin r)) ≤ thin (Fin r) ∅ := by
      rw [thin_many _ (by simpa using hr)]; exact le_max_right _ _
    rw [Fintype.card_fin, card_empty] at this
    push_cast at this
    linarith
  · norm_num

/-- The square sums with exceptional slots. -/
theorem cumulant_except (h : Setting β ν i j) : CumulantExcept i j ν := by
  classical
  refine ⟨1/40000, by norm_num, 1503, 1/10^4, by norm_num, fun η hη hη1 C₀ => ?_⟩
  obtain ⟨n₀, C, hn₀, hC, hsq⟩ := kernel_square h (ρ := 1 + η) (by linarith)
    (by norm_num at hη1 ⊢; linarith) C₀
  have hn₀' : (1:ℝ) ≤ n₀ := by exact_mod_cast hn₀
  refine ⟨16 * C * n₀, by nlinarith, 1, fun R hR hrec w hw hw1 r hr T => ?_⟩
  have hR0 : (0:ℝ) < R := by exact_mod_cast hR
  have hR1 : 1 / (R:ℝ) ≤ 1 := by rw [div_le_one hR0]; exact_mod_cast hR
  have hw0 : 0 < w := lt_of_lt_of_le (by positivity) hw
  have hb : 0 < double i j ν R := (Growth.profile h.state h.ne).double_pos R
  have hY : 0 < unit i j ν R := by unfold unit; positivity
  have h1 := square_le (i := i) (j := j) (ν := ν) (slab 1 1 R) R r hY
    (fun x => ∀ k ∉ T, ((x k).val 0 : ℝ) ≤ w * R)
    (B := 256 * (C * (max n₀ r : ℕ)) ^ (3006 * r) * w ^ (thin (Fin r) T / 10)) fun X hX => by
      have h2 := hsq (max n₀ r) (le_max_left _ _) R hR hrec (Fin r) (by simpa using hr) (by simp) T
        ⟨0, by omega⟩ 0 w 1 hw hR1 X (fun x hx k => by
          obtain ⟨y, -, rfl⟩ := hX x hx
          exact (mem_slab (y k).2).1) (fun x hx k hk => by
          obtain ⟨y, hy, rfl⟩ := hX x hx
          exact ⟨(mem_slab (y k).2).2.1, hy k hk⟩) fun x hx => by
          obtain ⟨y, hy, rfl⟩ := hX x hx
          have h3 := (mem_slab (y ⟨0, by omega⟩).2).2
          exact ⟨by exact_mod_cast h3.1, by rw [zero_add]; exact h3.2⟩
      rw [Fintype.card_fin, Real.one_rpow, mul_one] at h2
      refine h2.trans_eq ?_
      ring
  refine (le_of_eq ?_).trans (h1.trans ((root_le hC hn₀ (by omega) rfl _).trans ?_))
  · congr!
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  rw [root_rpow hw0.le]
  refine Real.rpow_le_rpow_of_exponent_ge hw0 hw1 ?_
  have h4 : (Fintype.card (Fin r) : ℝ) / 8 - 3 * #T ≤ thin (Fin r) T := by
    rw [thin_many _ (by simpa using hr)]; exact le_max_right _ _
  have h5 : (0:ℝ) ≤ #T := Nat.cast_nonneg _
  have h6 : (4:ℝ) ≤ r := by exact_mod_cast hr
  rw [Fintype.card_fin] at h4
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Cumulant.Count
end
