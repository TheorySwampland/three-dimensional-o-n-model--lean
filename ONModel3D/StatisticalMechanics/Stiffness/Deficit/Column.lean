module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Chain
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Floor
public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Section

/-! A column of layers with bounded additional weights. The imaginary rotation
multiplies its integral at most by the quotient of the two transfer norms for
every step, up to the ends and the additional weights. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open MeasureTheory LeeYang PhaseDiagram
open FixedCenter.Large.Charge
open FixedCenter.Large.Cylinder (tail integral_chain)
open scoped InnerProductSpace

variable {N : ℕ+} {i j : Fin N} {β t a : ℝ} {B E : Type} [Fintype B] [Fintype E] {u v : E → B}
  {W : ℕ → C(B → Spin N, ℝ)} {c : ℕ → ℝ}


/-- The weight of one layer. -/
def layerFactor (β : ℝ) (u v : E → B) (W : C(B → Spin N, ℝ)) (x : B → Spin N) : ℝ :=
  Real.exp (bondPotential N β u v x + W x)

/-- The exponent between two layers without a rotation. -/
def coupling (β : ℝ) (x y : B → Spin N) : ℝ := β * ∑ b, ⟪(x b).val, (y b).val⟫_ℝ

/-- The rotated integral over a column with `n` steps. -/
def columnValue (hij : i ≠ j) (β t : ℝ) (u v : E → B) (W : ℕ → C(B → Spin N, ℝ)) (n : ℕ) : ℂ :=
  ∫ σ : Fin (n + 1) → B → Spin N, (∏ k : Fin (n + 1), (layerFactor β u v (W k) (σ k) : ℂ)) *
    ∏ k : Fin n, Complex.exp (exponent β (fun _ => (plane hij).turn) (fun _ => (t : ℂ))
      (σ k.castSucc, σ k.succ)) ∂Measure.pi fun _ => prior B N

/-- The integral without a rotation. -/
def columnWeight (β : ℝ) (u v : E → B) (W : ℕ → C(B → Spin N, ℝ)) (n : ℕ) : ℝ :=
  ∫ σ : Fin (n + 1) → B → Spin N, (∏ k : Fin (n + 1), layerFactor β u v (W k) (σ k)) *
    ∏ k : Fin n, Real.exp (coupling β (σ k.castSucc) (σ k.succ)) ∂Measure.pi fun _ => prior B N

theorem abs_coupling_le (hβ : 0 ≤ β) (x y : B → Spin N) :
    |coupling β x y| ≤ β * Fintype.card B := by
  rw [coupling, abs_mul, abs_of_nonneg hβ]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum fun b _ => FixedCenter.Large.Cylinder.inner_mem (x b) (y b)).trans_eq ?_)) hβ
  simp

omit [Fintype E] in
private theorem continuous_coupling : Continuous fun p : (B → Spin N) × (B → Spin N) =>
    coupling β p.1 p.2 :=
  continuous_const.mul (continuous_finsetSum _ fun b _ =>
    ((continuous_subtypeVal.comp ((continuous_apply b).comp continuous_fst)).inner
      (continuous_subtypeVal.comp ((continuous_apply b).comp continuous_snd))))

theorem norm_columnValue_le (hij : i ≠ j) (hβ : 0 ≤ β) (hV : ∀ x, |bondPotential N β u v x| ≤ a)
    (hW : ∀ l x, |W l x| ≤ c l) (n : ℕ) :
    ‖columnValue hij β t u v W n‖ ≤
      Real.exp (∑ k ∈ Finset.range (n + 1), c k + a) * stripLevel (N := N) hij β t u v ^ n := by
  let V := bondPotential N β u v
  let b : C(B → Spin N, ℂ) := halfWeight V
  let ψ (l : ℕ) : C(B → Spin N, ℂ) :=
    ⟨fun x => (Real.exp (W l x) : ℂ), Complex.continuous_ofReal.comp (W l).continuous.rexp⟩
  let G := expKernel (exponent β (fun _ : B => (plane hij).turn) fun _ => (t : ℂ))
  let φ (l : ℕ) : C(B → Spin N, ℂ) := b * (ψ l * b)
  have hφ (l : ℕ) (x : B → Spin N) : φ l x = (layerFactor β u v (W l) x : ℂ) := by
    change (Real.exp (V x / 2) : ℂ) * ((Real.exp (W l x) : ℂ) * (Real.exp (V x / 2) : ℂ)) = _
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, ← Real.exp_add, ← Real.exp_add, layerFactor]
    congr 2
    change V x / 2 + (W l x + V x / 2) = V x + W l x
    ring
  have h := norm_chain_le (μ := prior B N) (K := strip hij β t u v) (G := G) (b := b) (ψ := ψ)
    (φ := φ) (c := c) (r := stripLevel (N := N) hij β t u v) (fun _ _ => rfl)
    (layerKernel_positive hβ _ _) (bounded_top _) (fun _ => rfl) (fun l x => by
      change ‖(Real.exp (W l x) : ℂ)‖ ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_exp.mpr ((le_abs_self _).trans (hW l x))) n
  have hi := integral_chain (prior B N) φ (fun _ => G) n 0
  rw [← hi] at h
  simp only [zero_add, hφ] at h
  have hb : ∫ y, ‖b y‖ ^ 2 ∂prior B N ≤ Real.exp a := by
    have h1 (y : B → Spin N) : ‖b y‖ ^ 2 ≤ Real.exp a := by
      change ‖(Real.exp (V y / 2) : ℂ)‖ ^ 2 ≤ _
      rw [Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_natCast_mul]
      refine Real.exp_le_exp.mpr (le_trans (le_of_eq ?_) ((le_abs_self _).trans (hV y)))
      push_cast
      change 2 * (V y / 2) = V y
      ring
    refine (integral_mono ((b.continuous.norm.pow 2).integrable_of_hasCompactSupport
      (.of_compactSpace _)) (integrable_const (Real.exp a)) h1).trans_eq ?_
    simp
  refine h.trans ((mul_le_mul_of_nonneg_left hb (mul_nonneg (Real.exp_pos _).le
    (pow_nonneg (level_nonneg _ _ _ _) n))).trans_eq ?_)
  rw [Real.exp_add]
  exact mul_right_comm _ _ _

theorem le_columnWeight (hij : i ≠ j) (hβ : 0 ≤ β) (hV : ∀ x, |bondPotential N β u v x| ≤ a)
    (ha : β * Fintype.card B ≤ a) (hW : ∀ l x, |W l x| ≤ c l) (n : ℕ) :
    stripLevel (N := N) hij β 0 u v ^ n ≤
      Real.exp (∑ k ∈ Finset.range (n + 1), c k + 8 * a) * columnWeight β u v W n := by
  let V := bondPotential N β u v
  let b : C(B → Spin N, ℝ) := ⟨fun x => Real.exp (V x / 2), (V.continuous.div_const 2).rexp⟩
  let G : C((B → Spin N) × (B → Spin N), ℝ) :=
    ⟨fun p => Real.exp (coupling β p.1 p.2), continuous_coupling.rexp⟩
  let K₀ : C((B → Spin N) × (B → Spin N), ℝ) :=
    ⟨fun p => b p.1 * G p * b p.2, ((b.continuous.comp continuous_fst).mul G.continuous).mul
      (b.continuous.comp continuous_snd)⟩
  let φ (l : ℕ) : C(B → Spin N, ℝ) :=
    ⟨layerFactor β u v (W l), (V.continuous.add (W l).continuous).rexp⟩
  have ha0 : 0 ≤ a := (mul_nonneg hβ (Nat.cast_nonneg _)).trans ha
  have hb (x : B → Spin N) : Real.exp (-(a / 2)) ≤ b x ∧ b x ≤ Real.exp (a / 2) := by
    obtain ⟨h1, h2⟩ := abs_le.mp (hV x)
    exact ⟨Real.exp_le_exp.mpr (by linarith only [h1]), Real.exp_le_exp.mpr (by linarith only [h2])⟩
  have hG (p : (B → Spin N) × (B → Spin N)) : Real.exp (-a) ≤ G p ∧ G p ≤ Real.exp a := by
    obtain ⟨h1, h2⟩ := abs_le.mp ((abs_coupling_le hβ p.1 p.2).trans ha)
    exact ⟨Real.exp_le_exp.mpr h1, Real.exp_le_exp.mpr h2⟩
  have h := le_chain (μ := prior B N) (K := strip hij β 0 u v) (K₀ := K₀) (G := G) (b := b)
    (φ := φ) (c := c) (c₀ := Real.exp (-(2 * a))) (c₁ := Real.exp (2 * a))
    (fun p => (Real.exp_pos _).le) (fun x => (Real.exp_pos _).le) (fun _ _ => rfl)
    (fun p => layerKernel_zero β (fun _ => (plane hij).turn) V p)
    (layerKernel_hermitian hβ _ _) (layerKernel_positive hβ _ _) (fun l x => by
      change Real.exp (-c l) * (Real.exp (V x / 2) * Real.exp (V x / 2)) ≤ Real.exp (V x + W l x)
      rw [← Real.exp_add, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith only [(abs_le.mp (hW l x)).1]))
    (Real.exp_pos _) (fun p => by
      have h1 := mul_le_mul (mul_le_mul (hb p.1).1 (hG p).1 (Real.exp_pos _).le (Real.exp_pos _).le)
        (hb p.2).1 (Real.exp_pos _).le (mul_nonneg (Real.exp_pos _).le (Real.exp_pos _).le)
      rw [← Real.exp_add, ← Real.exp_add] at h1
      exact (le_of_eq (congrArg Real.exp (by ring))).trans h1)
    (Real.exp_pos _) (fun x y => by
      have h1 := mul_le_mul (hG (x, y)).2 (hb y).2 (Real.exp_pos _).le (Real.exp_pos _).le
      rw [← Real.exp_add] at h1
      have h2 := mul_le_mul_of_nonneg_left (h1.trans (Real.exp_le_exp.mpr
        (by linarith only [ha0] : a + a / 2 ≤ 2 * a))) (Real.exp_pos (V x / 2)).le
      refine le_trans (le_of_eq ?_) (h2.trans_eq (mul_comm _ _))
      exact mul_assoc _ _ _) n
  have hi := integral_chain (prior B N) φ (fun _ => G) n 0
  rw [← hi] at h
  simp only [zero_add] at h
  have he : (Real.exp (-(2 * a)) / Real.exp (2 * a)) ^ 2 = Real.exp (-(8 * a)) := by
    rw [← Real.exp_sub, ← Real.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [he] at h
  have h2 := mul_le_mul_of_nonneg_right h (Real.exp_pos (8 * a)).le
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h2
  refine h2.trans (le_of_eq ?_)
  rw [Real.exp_add]
  exact mul_right_comm _ _ _

/-- The rotated integral is at most a power of the quotient of the norms. -/
theorem columnValue_le (hij : i ≠ j) (hβ : 0 ≤ β) (hV : ∀ x, |bondPotential N β u v x| ≤ a)
    (ha : β * Fintype.card B ≤ a) (hW : ∀ l x, |W l x| ≤ c l) {n : ℕ} {q : ℝ}
    (hq : Real.log (stripLevel (N := N) hij β t u v) ≤
      Real.log (stripLevel (N := N) hij β 0 u v) + q) :
    ‖columnValue hij β t u v W n‖ ≤
      Real.exp (2 * ∑ k ∈ Finset.range (n + 1), c k + 9 * a + n * q) * columnWeight β u v W n := by
  have h0 : 0 < stripLevel (N := N) hij β 0 u v := level_pos hβ _ _ _
  have h1 : 0 < stripLevel (N := N) hij β t u v := level_pos hβ _ _ _
  have h2 : stripLevel (N := N) hij β t u v ≤ Real.exp q * stripLevel (N := N) hij β 0 u v := by
    rw [← Real.exp_log h1, ← Real.exp_log h0, ← Real.exp_add, add_comm q]
    exact Real.exp_le_exp.mpr hq
  have h3 := pow_le_pow_left₀ h1.le h2 n
  rw [mul_pow, ← Real.exp_natCast_mul] at h3
  calc
    _ ≤ Real.exp (∑ k ∈ Finset.range (n + 1), c k + a) * stripLevel (N := N) hij β t u v ^ n :=
      norm_columnValue_le hij hβ hV hW n
    _ ≤ Real.exp (∑ k ∈ Finset.range (n + 1), c k + a) * (Real.exp (n * q) *
        (Real.exp (∑ k ∈ Finset.range (n + 1), c k + 8 * a) * columnWeight β u v W n)) :=
      mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left
        (le_columnWeight hij hβ hV ha hW n) (Real.exp_pos _).le)) (Real.exp_pos _).le
    _ = _ := by
      rw [← mul_assoc, ← mul_assoc, ← Real.exp_add, ← Real.exp_add]
      congr 2
      ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
