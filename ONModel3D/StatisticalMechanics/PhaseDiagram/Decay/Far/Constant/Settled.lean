module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Leaf
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant.Series

/-! The sine of the smoothed double label under two far legs settles on a still interval. The
low orders settle by `settle_start`, and the high ones are small by the row bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant

open Finset MeasureTheory
open Duration (Window window windowed two spread spread_cons continuous_window continuous_spread
  windowed_re windowed_unbalanced)
open Ratio (IsSource wave)
open Ratio.Far (seed seed_nonneg sum_seed)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

/-- The smoothed double label of the inner scale `a`. -/
def soft (i j : Fin N) (a w : ℕ) : SpinConfiguration N → ℝ :=
  mild i j (box (2 ^ a)) (seed (2 ^ a)) (leaf a w)

/-- The change of the two far legs between two scales. -/
def change (i j : Fin N) (m n : ℕ) (σ : SpinConfiguration N) : ℂ :=
  conj (window i j (wave n) σ) ^ 2 - conj (window i j (wave m) σ) ^ 2

theorem continuous_change (m n : ℕ) : Continuous (change (N := N) i j m n) :=
  ((Complex.continuous_conj.comp (continuous_window i j _)).pow 2).sub
    ((Complex.continuous_conj.comp (continuous_window i j _)).pow 2)

theorem change_re (m n : ℕ) (σ : SpinConfiguration N) : (change i j m n σ).re =
    far i j (wave n) (wave n) σ - far i j (wave m) (wave m) σ := by
  rw [change, Complex.sub_re, ← map_pow, ← map_pow, Complex.conj_re, Complex.conj_re, sq, sq]
  rfl

theorem integral_change (m n : ℕ) (P Q : Multiset Window) :
    ∫ σ, (spread i j P Q σ * change i j m n σ).re ∂ν.toMeasure =
      windowed i j ν P (wave n ::ₘ wave n ::ₘ Q) - windowed i j ν P (wave m ::ₘ wave m ::ₘ Q) := by
  have hi (Q : Multiset Window) : Integrable (fun σ => (spread i j P Q σ).re) ν.toMeasure :=
    (Complex.continuous_re.comp (continuous_spread i j P Q)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  rw [windowed_re, windowed_re, ← integral_sub (hi _) (hi _)]
  refine integral_congr_ae (.of_forall fun σ => ?_)
  dsimp only
  rw [← Complex.sub_re, spread_cons, spread_cons, spread_cons, spread_cons, change]
  congr 1
  ring

theorem exists_lower (f : ℕ → ℝ) (hf : ∀ k, 0 < f k) (J : ℕ) : ∃ κ : ℝ, 0 < κ ∧ ∀ k < J, κ ≤ f k := by
  induction J with
  | zero => exact ⟨1, one_pos, by simp⟩
  | succ J ih =>
    obtain ⟨κ, hκ, h⟩ := ih
    refine ⟨min κ (f J), lt_min hκ (hf J), fun k hk => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h1 | rfl
    · exact (min_le_left _ _).trans (h k h1)
    · exact min_le_right _ _

theorem soft_settled (h : Threshold.BoundaryState β ν) (hij : i ≠ j) {w q : ℕ} (hw : 1 ≤ w)
    (hq : 11 ≤ q) {t η : ℝ} (ht : 0 < t) (ht2 : t ≤ 1 / 2)
    (htw : t * (1536000000 * (w:ℝ) ^ 3) ≤ 1 / 4) (hη : 0 < η) :
    ∃ κ : ℝ, 0 < κ ∧ ∀ a n : ℕ, w ≤ 2 ^ a → a + q ≤ n → Combine.Still i j ν κ (a + q) n →
      |∫ σ, Real.sin (t * 2 ^ a * soft i j a w σ) * (far i j (wave n) (wave n) σ -
        far i j (wave (a + q)) (wave (a + q)) σ) ∂ν.toMeasure| ≤ t * 2 ^ a * η := by
  obtain ⟨B, hB⟩ := two_bulk h hij w q hq
  obtain ⟨J, hJ⟩ := exists_pow_lt_of_lt_one (show 0 < η * (3 / 4) / (4 * B ^ 2 + 1) by positivity)
    (by norm_num : (1 / 2 : ℝ) < 1)
  let H : ℝ := 512 * (w:ℝ) ^ 3 * 8 ^ q
  choose f hf0 hf using fun k : ℕ => settle_start h hij (2 * k) H (by positivity : 0 < η * (3 / 4))
  obtain ⟨κ, hκ, hκf⟩ := exists_lower f hf0 J
  refine ⟨κ, hκ, fun a n ha hn hstill => ?_⟩
  set m := a + q with hm
  set A : ℝ := 1536000000 * (w:ℝ) ^ 3 / 2 ^ a with hA
  have hA0 : 0 ≤ A := by positivity
  have hs : (0:ℝ) < t * 2 ^ a := by positivity
  have hsA : t * 2 ^ a * A ≤ 1 / 4 := by rw [hA]; field_simp; linarith
  have hr : 2 ^ (a + 1) ≤ 2 ^ m / 1000 := by
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    calc 2 ^ (a + 1) * 1000 ≤ 2 ^ (a + 1) * 2 ^ 10 := Nat.mul_le_mul_left _ (by norm_num)
      _ = 2 ^ (a + 11) := by rw [← pow_add]
      _ ≤ _ := Nat.pow_le_pow_right two_pos (by omega)
  let inner (g : Window) : Prop := (0 ≤ g ∧ g.support ⊆ box (2 ^ m / 1000) ∧ ∀ x, g x ≤ H / 8 ^ m) ∧
    g ≤ roof a w ∧ two i j ν g (roof a w) ≤ A
  have hin (x : Site) (hx : x ∈ box (2 ^ a)) : inner (leaf a w x) :=
    ⟨⟨leaf_nonneg a w x, (leaf_source hx).support.trans (Ratio.box_mono hr), fun y =>
      (leaf_le hw ha x y).trans_eq (by simp only [H, hm, pow_add]; field_simp)⟩,
      leaf_roof hw ha hx, two_leaf h hij hx⟩
  have hv (x : Site) (_ : x ∈ box (2 ^ a)) : 0 ≤ seed (2 ^ a) x := seed_nonneg _ x
  have h1 : ∑ x ∈ box (2 ^ a), seed (2 ^ a) x = 1 := sum_seed subset_rfl
  -- the tables which are not balanced vanish
  have zero (P Q : Multiset Window) (hc : P.card ≠ Q.card + 2) :
      ∫ σ, (spread i j P Q σ * change i j m n σ).re ∂ν.toMeasure = 0 := by
    rw [integral_change, windowed_unbalanced h hij (by simpa using hc),
      windowed_unbalanced h hij (by simpa using hc), sub_zero]
  have hterm (k : ℕ) : (t * 2 ^ a) ^ (2 * k + 1) / (2 * k + 1).factorial *
      |∫ σ, soft i j a w σ ^ (2 * k + 1) * (change i j m n σ).re ∂ν.toMeasure| ≤
        t * 2 ^ a * (η * (3 / 4)) * (1 / 4) ^ k := by
    have hf1 : (1:ℝ) ≤ (2 * k + 1).factorial := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
    rcases lt_or_ge k J with hk | hk
    · have h2 := power_le hv h1 hin (continuous_change (i := i) (j := j) m n) (ν := ν)
        (k := 2 * k + 1) (b := η * (3 / 4) / 2 ^ (m * (2 * k))) fun P Q hP hQ hc => by
          by_cases hb : P.card = Q.card + 2
          · rw [integral_change]
            have e (z : Window) : z ::ₘ z ::ₘ Q = Q + {z, z} := by
              rw [add_comm, Multiset.insert_eq_cons, Multiset.cons_add, Multiset.singleton_add]
            rw [e, e]
            refine hf k m n hn (hstill.mono (hκf k hk) le_rfl) P Q (by omega) (by omega)
              fun g hg => ?_
            rcases Multiset.mem_add.mp hg with hg | hg
            exacts [(hP g hg).1, (hQ g hg).1]
          · rw [zero P Q hb, abs_zero]; positivity
      have h3 : t * 2 ^ a / 2 ^ m ≤ 1 / 2 := by
        rw [div_le_iff₀ (by positivity)]
        have : (2:ℝ) ^ a ≤ 2 ^ m := pow_le_pow_right₀ (by norm_num) (by omega)
        exact mul_le_mul ht2 this (by positivity) (by norm_num)
      calc _ ≤ (t * 2 ^ a) ^ (2 * k + 1) * (η * (3 / 4) / 2 ^ (m * (2 * k))) :=
            mul_le_mul (div_le_self (by positivity) hf1) h2 (abs_nonneg _) (by positivity)
        _ = t * 2 ^ a * (η * (3 / 4)) * (t * 2 ^ a / 2 ^ m) ^ (2 * k) := by
            rw [div_pow, pow_succ, ← pow_mul]; ring
        _ ≤ t * 2 ^ a * (η * (3 / 4)) * (1 / 2) ^ (2 * k) := by gcongr
        _ = _ := by rw [pow_mul]; norm_num
    · have h2 := power_le hv h1 hin (continuous_change (i := i) (j := j) m n) (ν := ν)
        (k := 2 * k + 1) (b := 2 * ((2 * k + 2).factorial * (B ^ 2 * A ^ (2 * k))))
        fun P Q hP hQ hc => by
          by_cases hb : P.card = Q.card + 2
          · rw [integral_change]
            have g (l : ℕ) (hl : m ≤ l) := pair_row h hij (roof_nonneg a w) (P := P) (Q := Q)
              (fun f hf => ⟨(hP f hf).1.1, (hP f hf).2.1⟩) (fun f hf => (hQ f hf).1.1) hb l
              (fun f hf => (hQ f hf).2.2) (hB a l hl) hA0
            have hp : P.card = 2 * k + 2 := by omega
            have hq' : Q.card = 2 * k := by omega
            rw [hp, hq'] at g
            refine (abs_sub _ _).trans ?_
            linarith [g n hn, g m le_rfl]
          · rw [zero P Q hb, abs_zero]; positivity
      have hfac : ((2 * k + 2).factorial : ℝ) = (2 * k + 2) * (2 * k + 1).factorial := by
        rw [Nat.factorial_succ]; push_cast; ring
      have hk2 : ((k:ℝ) + 1) ≤ 2 ^ k := by exact_mod_cast Nat.lt_two_pow_self (n := k)
      calc _ ≤ (t * 2 ^ a) ^ (2 * k + 1) / (2 * k + 1).factorial *
              (2 * ((2 * k + 2).factorial * (B ^ 2 * A ^ (2 * k)))) :=
            mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = t * 2 ^ a * (4 * B ^ 2) * ((k:ℝ) + 1) * (t * 2 ^ a * A) ^ (2 * k) := by
            rw [hfac, mul_pow (t * 2 ^ a) A, pow_succ]; field_simp; ring
        _ ≤ t * 2 ^ a * (4 * B ^ 2) * 2 ^ k * (1 / 4) ^ (2 * k) := by gcongr
        _ ≤ t * 2 ^ a * (4 * B ^ 2) * ((1 / 2) ^ J * (1 / 4) ^ k) := by
            rw [mul_assoc]
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            have e : (2:ℝ) ^ k * (1 / 4) ^ (2 * k) = (1 / 2) ^ k * (1 / 4) ^ k := by
              rw [pow_mul, ← mul_pow, ← mul_pow]; norm_num
            have e2 : (1 / 2 : ℝ) ^ k * (1 / 4) ^ k ≤ (1 / 2) ^ J * (1 / 4) ^ k :=
              mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one (by norm_num) (by norm_num) hk)
                (by positivity)
            rw [e]; exact e2
        _ ≤ _ := by
            have : 4 * B ^ 2 * (1 / 2) ^ J ≤ η * (3 / 4) := by
              have h3 := (lt_div_iff₀ (by positivity)).mp hJ
              nlinarith [pow_pos (by norm_num : (0:ℝ) < 1 / 2) J]
            calc _ = t * 2 ^ a * (4 * B ^ 2 * (1 / 2) ^ J) * (1 / 4) ^ k := by ring
              _ ≤ _ := by gcongr
  have hfin := sine_le (μ := ν.toMeasure) (continuous_mild (i := i) (j := j) (box (2 ^ a))
    (seed (2 ^ a)) (leaf a w)) (continuous_change (i := i) (j := j) m n)
    (fun k => (((continuous_mild _ _ _).pow k).mul (Complex.continuous_re.comp
      (continuous_change m n))).integrable_of_hasCompactSupport (.of_compactSpace _)) hs.le hterm
  simp only [change_re] at hfin
  refine hfin.trans (le_of_eq (by ring))

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Constant
end
