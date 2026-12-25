module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten.Square.Drift

/-! The square function of a symmetric matrix martingale on a regular finite tree,
positive/dominance.md: the moments of the fourth trace are bounded by the moments of the
Hilbert-Schmidt norm of the sum of the conditional squares. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten

open Matrix Finset

variable {Ω : Type} [Fintype Ω] {T : Tree Ω} {m : Type} [Fintype m]
variable {H : ℕ → Ω → Matrix m m ℝ}

/-- The sum of the conditional squares of the steps. -/
def bracket (T : Tree Ω) (H : ℕ → Ω → Matrix m m ℝ) (S : ℕ) (ω : Ω) : Matrix m m ℝ :=
  ∑ s ∈ range S, gain T H s ω

theorem bracket_posSemidef (hs : ∀ s ω, (H s ω)ᵀ = H s ω) (S : ℕ) (ω : Ω) :
    (bracket T H S ω).PosSemidef := posSemidef_sum _ fun s _ => gain_posSemidef hs s ω

theorem sum_trace_gain_le (hs : ∀ s ω, (H s ω)ᵀ = H s ω) (S : ℕ) (ω : Ω) :
    ∑ s ∈ range S, trace (gain T H s ω * gain T H s ω) ≤
      trace (bracket T H S ω * bracket T H S ω) := by
  conv_rhs => rw [bracket, Matrix.sum_mul, trace_sum]
  refine sum_le_sum fun s h => ?_
  rw [Matrix.mul_sum, trace_sum]
  exact single_le_sum (f := fun t => trace (gain T H s ω * gain T H t ω))
    (fun t _ => trace_posSemidef_mul_nonneg (gain_posSemidef hs s ω) (gain_posSemidef hs t ω)) h

/-- Doob's inequality for the root of the fourth trace. -/
theorem exists_mean_maximal_le (n : ℕ) : ∃ C, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω) (m : Type) [Fintype m] (H : ℕ → Ω → Matrix m m ℝ),
      T.Martingale H → (∀ s ω, (H s ω)ᵀ = H s ω) → ∀ S : ℕ,
      T.mean (fun ω => Tree.maximal (fun s ω => √(quartic (H s ω))) S ω ^ (2*n+2)) ≤
        C * T.mean fun ω => quartic (H S ω) ^ (n+1) := by
  let p : ℝ := (2*n+2 : ℕ)
  have hp : 1 < p := by
    simp only [p, Nat.one_lt_cast]
    omega
  have hp1 : 0 < p - 1 := by linarith
  have hp0 : 0 < p := by linarith
  refine ⟨(p / (p-1)) ^ p, by positivity, fun Ω _ T m _ H hH hs S => ?_⟩
  let X : ℕ → Ω → ℝ := fun s ω => √(quartic (H s ω))
  have hX (s : ℕ) (ω : Ω) : 0 ≤ X s ω := Real.sqrt_nonneg _
  have h1 := Tree.moment_maximal_le hp hX (fun s => (hH.known s).comp fun A => √(quartic A))
    (sqrt_quartic_le_cond hH hs) S
  have h2 := Real.rpow_le_rpow (T.moment_nonneg p _) h1 hp0.le
  rw [Real.mul_rpow (by positivity) (T.moment_nonneg p _), T.moment_rpow hp0,
    T.moment_rpow hp0] at h2
  have h3 (ω : Ω) : 0 ≤ Tree.maximal X S ω := (hX 0 ω).trans (Tree.le_maximal X S.zero_le ω)
  have h4 (ω : Ω) : X S ω ^ (2*n+2) = quartic (H S ω) ^ (n+1) := by
    rw [show 2*n+2 = 2*(n+1) by ring, pow_mul, Real.sq_sqrt (quartic_nonneg (hs S ω))]
  simpa only [p, abs_of_nonneg (h3 _), abs_of_nonneg (hX _ _), Real.rpow_natCast, h4] using h2

/-- The sum of the drifts, with the exchange for the final value. -/
theorem sum_drift_le (hH : T.Martingale H) (hs : ∀ s ω, (H s ω)ᵀ = H s ω) (n S : ℕ) :
    ∑ s ∈ range S, T.mean (fun ω =>
      (quartic (H s ω) + trace (gain T H s ω * gain T H s ω)) ^ n *
        (trace (H s ω * H s ω * gain T H s ω) + trace (gain T H s ω * gain T H s ω))) ≤
    T.mean fun ω => (Tree.maximal (fun s ω => √(quartic (H s ω))) S ω ^ 2 +
        √(trace (bracket T H S ω * bracket T H S ω)) ^ 2) ^ n *
      (Tree.maximal (fun s ω => √(quartic (H s ω))) S ω *
        √(trace (bracket T H S ω * bracket T H S ω)) +
        √(trace (bracket T H S ω * bracket T H S ω)) ^ 2) := by
  let X : ℕ → Ω → ℝ := fun s ω => √(quartic (H s ω))
  let b : ℕ → Ω → ℝ := fun s ω => trace (gain T H s ω * gain T H s ω)
  let k : ℕ → Ω → ℝ := fun s ω => (quartic (H s ω) + b s ω) ^ n
  let Q : Ω → ℝ := fun ω => trace (bracket T H S ω * bracket T H S ω)
  have hG (s : ℕ) (ω : Ω) : (gain T H s ω).PosSemidef := gain_posSemidef hs s ω
  have hB (ω : Ω) : (bracket T H S ω).PosSemidef := bracket_posSemidef hs S ω
  have hGk (s : ℕ) : T.Known s (gain T H s) := T.known_cond s _
  have hb (s : ℕ) (ω : Ω) : 0 ≤ b s ω := trace_posSemidef_mul_nonneg (hG s ω) (hG s ω)
  have hq (s : ℕ) (ω : Ω) : 0 ≤ quartic (H s ω) := quartic_nonneg (hs s ω)
  have hQ (ω : Ω) : 0 ≤ Q ω := trace_posSemidef_mul_nonneg (hB ω) (hB ω)
  have hk (s : ℕ) (ω : Ω) : 0 ≤ k s ω := pow_nonneg (add_nonneg (hq s ω) (hb s ω)) n
  have hkk (s : ℕ) : T.Known s (k s) :=
    (hH.known s).comp₂ (hGk s) fun A B => (quartic A + trace (B * B)) ^ n
  have h1 (s : ℕ) (h : s ∈ range S) :
      T.mean (fun ω => k s ω * (trace (H s ω * H s ω * gain T H s ω) + b s ω)) ≤
        T.mean fun ω => k s ω * (trace (H S ω * H S ω * gain T H s ω) + b s ω) := by
    simp only [mul_add, T.mean_add]
    exact add_le_add_left (mean_trace_square_le hH hs (mem_range.1 h).le (hGk s) (hG s)
      (hkk s) (hk s)) _
  refine (sum_le_sum h1).trans ?_
  rw [← T.mean_sum]
  refine Tree.mean_mono fun ω => ?_
  have hu : 0 ≤ Tree.maximal X S ω :=
    (Real.sqrt_nonneg _).trans (Tree.le_maximal X S.zero_le ω)
  have h2 (s : ℕ) (h : s ∈ range S) : k s ω ≤ (Tree.maximal X S ω ^ 2 + √(Q ω) ^ 2) ^ n := by
    refine pow_le_pow_left₀ (add_nonneg (hq s ω) (hb s ω)) (add_le_add ?_ ?_) n
    · rw [← Real.sq_sqrt (hq s ω)]
      exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Tree.le_maximal X (mem_range.1 h).le ω) 2
    · rw [Real.sq_sqrt (hQ ω)]
      exact (single_le_sum (f := fun s => b s ω) (fun s _ => hb s ω) h).trans
        (sum_trace_gain_le hs S ω)
  have h3 : trace (H S ω * H S ω * bracket T H S ω) ≤ Tree.maximal X S ω * √(Q ω) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (Tree.le_maximal X le_rfl ω)
      (Real.sqrt_nonneg _))
    rw [← Real.sqrt_mul (hq S ω)]
    refine Real.le_sqrt_of_sq_le (trace_square_sq_le (by rw [transpose_mul, hs]) ?_)
    have := (hB ω).isHermitian
    rwa [IsHermitian, conjTranspose_eq_transpose_of_trivial] at this
  have h4 : ∑ s ∈ range S, (trace (H S ω * H S ω * gain T H s ω) + b s ω) ≤
      Tree.maximal X S ω * √(Q ω) + √(Q ω) ^ 2 := by
    rw [sum_add_distrib, ← trace_sum, ← Matrix.mul_sum, Real.sq_sqrt (hQ ω)]
    exact add_le_add h3 (sum_trace_gain_le hs S ω)
  refine (sum_le_sum fun s h => mul_le_mul_of_nonneg_right (h2 s h) (add_nonneg
    (trace_posSemidef_mul_nonneg (posSemidef_mul_self (hs S ω)) (hG s ω)) (hb s ω))).trans ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left h4 (by positivity)

/-- The square function of a symmetric matrix martingale on a regular tree. -/
theorem symmetric_square (n : ℕ) {κ : ℝ} (hκ : 0 < κ) : ∃ C, 0 ≤ C ∧
    ∀ (Ω : Type) [Fintype Ω] (T : Tree Ω), T.Regular κ → ∀ (m : Type) [Fintype m]
      (H : ℕ → Ω → Matrix m m ℝ), T.Martingale H → (∀ s ω, (H s ω)ᵀ = H s ω) → H 0 = 0 →
      ∀ S : ℕ, T.mean (fun ω => quartic (H S ω) ^ (n+1)) ≤
        C * T.mean fun ω => trace (bracket T H S ω * bracket T H S ω) ^ (n+1) := by
  obtain ⟨C,hC,h1⟩ := exists_mean_quartic_le n hκ
  obtain ⟨D,hD,h2⟩ := exists_mean_maximal_le n
  obtain ⟨A,hA,h3⟩ := exists_absorb n (mul_nonneg hD hC)
  refine ⟨2 * A, by positivity, fun Ω _ T hT m _ H hH hs h0 S => ?_⟩
  have h1 := h1 Ω T hT m H hH hs
  have h2 := h2 Ω T m H hH hs S
  have h4 (t : ℕ) : T.mean (fun ω => quartic (H t ω) ^ (n+1)) ≤ C * ∑ s ∈ range t,
      T.mean (fun ω => (quartic (H s ω) + trace (gain T H s ω * gain T H s ω)) ^ n *
        (trace (H s ω * H s ω * gain T H s ω) + trace (gain T H s ω * gain T H s ω))) := by
    induction t with
    | zero => simp [h0, quartic, T.mean_const]
    | succ t ih =>
      rw [sum_range_succ, mul_add]
      linarith [h1 t]
  have h5 := mul_le_mul_of_nonneg_left
    ((h4 S).trans (mul_le_mul_of_nonneg_left (sum_drift_le hH hs n S) hC)) hD
  let X : ℕ → Ω → ℝ := fun s ω => √(quartic (H s ω))
  let v : Ω → ℝ := fun ω => √(trace (bracket T H S ω * bracket T H S ω))
  have hu (ω : Ω) : 0 ≤ Tree.maximal X S ω :=
    (Real.sqrt_nonneg _).trans (Tree.le_maximal X S.zero_le ω)
  have h6 := Tree.mean_mono (T := T) fun ω => h3 (Tree.maximal X S ω) (v ω) (hu ω)
    (Real.sqrt_nonneg _)
  simp only [div_eq_inv_mul] at h6
  rw [T.mean_mul, T.mean_add, T.mean_mul, T.mean_mul] at h6
  have h7 (ω : Ω) : v ω ^ (2*n+2) = trace (bracket T H S ω * bracket T H S ω) ^ (n+1) := by
    rw [show 2*n+2 = 2*(n+1) by ring, pow_mul, Real.sq_sqrt
      (trace_posSemidef_mul_nonneg (bracket_posSemidef hs S ω) (bracket_posSemidef hs S ω))]
  have h8 : T.mean (fun ω => quartic (H S ω) ^ (n+1)) ≤
      T.mean fun ω => Tree.maximal X S ω ^ (2*n+2) := by
    refine Tree.mean_mono fun ω => ?_
    rw [← Real.sq_sqrt (quartic_nonneg (hs S ω)), ← pow_mul]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (Tree.le_maximal X le_rfl ω) _
  simp only [h7] at h6
  linarith

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Schatten
end
