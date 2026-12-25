module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut.Term
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! The segments of the drift in the form needed for the far rows: at the scale `2 ^ i` at
most a small power of the scale many segments, and a gain in the square sum of the costs. See
positive/insert.md (8), (9) and slow/far.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut

open Matrix Finset

variable {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C ι : Type} [Fintype R]
  [Fintype C] [DecidableEq R] [DecidableEq C] [Fintype ι] {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)}
  {θ c₀ γ : ℝ}

/-- One division for all terms, for a threshold `d` of the costs. -/
theorem segments_of_terms (hθ : 0 ≤ θ) (hθ1 : θ < 1)
    (hf : ∀ M, Row.Fibered (fixed M)) (S : ι → Term T K R C fixed θ c₀ γ) {M : ℕ} (hM : 0 < M)
    {d : ℝ} (hd : 0 < d) : ∃ (q : ℕ) (f : ℕ → Ω → Fin q), q = (M+1)^Fintype.card ι * G M ∧
      (∀ j < K, T.Known j (f j)) ∧ (∀ ω, Row.Fibered fun j => f j ω) ∧
      ∀ ω, (∀ i, (S i).full ω ≤ d) → ∃ c : Fin q → ℝ,
        (∀ b, Row.Splits K (fun j => ∑ i, (S i).drift j ω)
          (fun j => j < K ∧ f j ω = b ∧ ¬ Row.Stop (fun j => f j ω) j) (c b)) ∧
        ∑ b, c b ^ 2 ≤ (Fintype.card ι : ℝ)^2 * c₀^2 *
          ((q:ℝ)^θ * (d^2 * (M:ℝ)^(-γ))^(1-θ) * d^(2*θ)) := by
  obtain ⟨q,f,hq,h1,h2,h3⟩ := common_label (T := T) (K := K) (x := fun i => (S i).clock)
    (fun i => (S i).known) (fun i => (S i).clock_nonneg) M (D := d^2) (by positivity) (fixed M) (hf M)
  refine ⟨q,f,hq,h1,h2,fun ω hω => ?_⟩
  let g (i : ι) (b : Fin q) : ℝ := (S i).size ω (part K (fun j => f j ω) b) ^ (1-θ) * (S i).full ω ^ θ
  refine ⟨fun b => ∑ i, c₀ * g i b,fun b => ?_,?_⟩
  · have h4 := splits_sum fun i => (S i).splits ω (part K (fun j => f j ω) b) fun j hj =>
      (mem_part.mp hj).1
    have h5 : (fun j => j ∈ part K (fun j => f j ω) b) =
        fun j => j < K ∧ f j ω = b ∧ ¬ Row.Stop (fun j => f j ω) j :=
      funext fun j => propext mem_part
    rwa [h5] at h4
  · let B := (q:ℝ)^θ * (d^2 * (M:ℝ)^(-γ))^(1-θ) * d^(2*θ)
    have h4 (i : ι) : ∑ b, g i b ^ 2 ≤ B := by
      have h5 := (S i).small hM hd ω (hω i) (fun j => f j ω) fun j j' hj =>
        ⟨(h3 ω j j' hj).1 i,(h3 ω j j' hj).2⟩
      have h6 := power_sum (fun b => (S i).size_nonneg ω (part K (fun j => f j ω) b))
        ((S i).full_nonneg ω) hθ hθ1 h5
      rw [Fintype.card_fin] at h6
      refine h6.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
      exact Real.rpow_le_rpow ((S i).full_nonneg ω) (hω i) (by linarith)
    have h5 (b : Fin q) : (∑ i, c₀ * g i b) ^ 2 ≤ Fintype.card ι * c₀^2 * ∑ i, g i b ^ 2 := by
      have h6 := sum_mul_sq_le_sq_mul_sq univ (fun _ : ι => (1:ℝ)) fun i => c₀ * g i b
      simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, mul_pow] at h6
      rw [← mul_sum (f := fun i => g i b ^ 2), ← mul_assoc] at h6
      exact h6
    refine (sum_le_sum fun b _ => h5 b).trans ?_
    rw [← mul_sum, sum_comm]
    have h6 : ∑ i, ∑ b, g i b ^ 2 ≤ Fintype.card ι * B := by
      refine (sum_le_sum fun i _ => h4 i).trans (le_of_eq ?_)
      rw [sum_const, card_univ, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_left h6 (by positivity)).trans (le_of_eq ?_)
    simp only [B]; ring

/-- The segments at all scales. The exponent `s` of the number of the parts is chosen small, and
the cost of the drift is a multiple `λ` of the sum of the costs of the terms. -/
theorem segments (n a : ℕ) {Cg s ζ : ℝ} (hCg : 1 ≤ Cg) (hs : 0 < s)
    (hs' : s * (n + a) ≤ 1/10000) (hθ : 0 ≤ θ) (hθ1 : θ < 1) (hγ : 0 ≤ γ)
    (hζ : 2 * ζ ≤ s * (γ * (1-θ) - θ * (n + a))) : ∃ C₀ l : ℝ, 0 < C₀ ∧ 0 < l ∧
    ∀ {Ω : Type} [Fintype Ω] {T : Schatten.Tree Ω} {K : ℕ} {R C ι : Type} [Fintype R] [Fintype C]
      [DecidableEq R] [DecidableEq C] [Fintype ι] {G : ℕ → ℕ} {fixed : ∀ M, ℕ → Fin (G M)},
      Fintype.card ι = n → (∀ M, 0 < M → (G M : ℝ) ≤ Cg * (M:ℝ)^a) → (∀ M, Row.Fibered (fixed M)) →
      ∀ S : ι → Term T K R C fixed θ c₀ γ, ∀ t > 0, ∀ i : ℕ, ∃ (q : ℕ) (f : ℕ → Ω → Fin q),
        (q:ℝ) ≤ C₀ * (2^i)^(1/10000:ℝ) ∧ (∀ j < K, T.Known j (f j)) ∧
        (∀ ω, Row.Fibered fun j => f j ω) ∧ ∀ ω, (l * ∑ i, (S i).full ω)^2 ≤ t → ∃ c : Fin q → ℝ,
          (∀ b, Row.Splits K (fun j => ∑ i, (S i).drift j ω)
            (fun j => j < K ∧ f j ω = b ∧ ¬ Row.Stop (fun j => f j ω) j) (c b)) ∧
          ∑ b, c b ^ 2 ≤ (2^i)^(-2*ζ) * t := by
  let C₀ : ℝ := 3^n * (Cg * 2^a)
  have hC₀ : 0 < C₀ := by positivity
  let l : ℝ := √((n:ℝ)^2 * c₀^2 * C₀^θ) + 1
  have hl : 0 < l := by positivity
  have hl2 : (n:ℝ)^2 * c₀^2 * C₀^θ ≤ l^2 := by
    have h1 := Real.sq_sqrt (show 0 ≤ (n:ℝ)^2 * c₀^2 * C₀^θ by positivity)
    have h2 := Real.sqrt_nonneg ((n:ℝ)^2 * c₀^2 * C₀^θ)
    simp only [l]
    nlinarith
  refine ⟨C₀,l,hC₀,hl,fun {Ω} _ {T K R C ι} _ _ _ _ _ {G fixed} hn hG hf S t ht i => ?_⟩
  let r : ℝ := 2^i
  have hr1 : 1 ≤ r := one_le_pow₀ (by norm_num)
  have hr0 : 0 < r := by linarith
  let y : ℝ := r^s
  have hy : 1 ≤ y := Real.one_le_rpow hr1 hs.le
  have hy0 : 0 < y := by linarith
  let M := ⌈y⌉₊
  have hM : 0 < M := Nat.ceil_pos.mpr hy0
  have hM' : (0:ℝ) < M := by exact_mod_cast hM
  have hyM : y ≤ M := Nat.le_ceil y
  have hMy : (M:ℝ) ≤ 2 * y := by
    have := Nat.ceil_lt_add_one hy0.le
    linarith
  let d := √t / l
  have hd : 0 < d := div_pos (Real.sqrt_pos.mpr ht) hl
  have hdt : d^2 = t / l^2 := by simp only [d]; rw [div_pow, Real.sq_sqrt ht.le]
  obtain ⟨q,f,hq,h1,h2,h3⟩ := segments_of_terms hθ hθ1 hf S hM hd
  have hqy : (q:ℝ) ≤ C₀ * y^(n+a) := by
    rw [hq, hn]
    push_cast
    have h4 : ((M:ℝ)+1)^n ≤ (3*y)^n := pow_le_pow_left₀ (by positivity) (by linarith) n
    have h5 : (G M : ℝ) ≤ Cg * (2*y)^a := (hG M hM).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hM'.le hMy a) (by linarith))
    refine (mul_le_mul h4 h5 (Nat.cast_nonneg _) (by positivity)).trans (le_of_eq ?_)
    simp only [C₀]
    rw [mul_pow, mul_pow, pow_add]; ring
  have hyr : y^(n+a) = r^(s*(n+a)) := by
    simp only [y]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hr0.le]; push_cast; rfl
  refine ⟨q,f,hqy.trans (mul_le_mul_of_nonneg_left ?_ hC₀.le),h1,h2,fun ω hω => ?_⟩
  · rw [hyr]
    exact Real.rpow_le_rpow_of_exponent_le hr1 hs'
  · have h4 : ∀ i, (S i).full ω ≤ d := fun i => by
      have h5 : 0 ≤ ∑ i, (S i).full ω := sum_nonneg fun i _ => (S i).full_nonneg ω
      have h6 := Real.le_sqrt_of_sq_le hω
      refine (single_le_sum (fun i _ => (S i).full_nonneg ω) (mem_univ i)).trans ?_
      rw [le_div_iff₀ hl]; linarith
    obtain ⟨c,h5,h6⟩ := h3 ω h4
    refine ⟨c,h5,h6.trans ?_⟩
    rw [hn]
    have h7 : (q:ℝ)^θ ≤ C₀^θ * r^(s*(n+a)*θ) := by
      refine (Real.rpow_le_rpow (Nat.cast_nonneg q) hqy hθ).trans (le_of_eq ?_)
      rw [Real.mul_rpow hC₀.le (by positivity), hyr, ← Real.rpow_mul hr0.le]
    have h8 : (d^2 * (M:ℝ)^(-γ))^(1-θ) * d^(2*θ) ≤ d^2 * r^(-(s*γ*(1-θ))) := by
      have h9 : (M:ℝ)^(-γ) ≤ r^(-(s*γ)) := by
        refine (Real.rpow_le_rpow_of_nonpos hy0 hyM (by linarith)).trans (le_of_eq ?_)
        simp only [y]
        rw [← Real.rpow_mul hr0.le]; congr 1; ring
      have h10 : (d^2 * (M:ℝ)^(-γ))^(1-θ) ≤ (d^2)^(1-θ) * r^(-(s*γ*(1-θ))) := by
        rw [Real.mul_rpow (sq_nonneg d) (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        refine (Real.rpow_le_rpow (by positivity) h9 (by linarith)).trans (le_of_eq ?_)
        rw [← Real.rpow_mul hr0.le]; congr 1; ring
      have h11 : (d^2)^(1-θ) * d^(2*θ) = d^2 := by
        rw [← Real.rpow_natCast d 2, ← Real.rpow_mul hd.le, ← Real.rpow_add hd]
        congr 1; push_cast; ring
      calc _ ≤ (d^2)^(1-θ) * r^(-(s*γ*(1-θ))) * d^(2*θ) :=
            mul_le_mul_of_nonneg_right h10 (by positivity)
        _ = (d^2)^(1-θ) * d^(2*θ) * r^(-(s*γ*(1-θ))) := by ring
        _ = _ := by rw [h11]
    have h9 : r^(s*(n+a)*θ) * r^(-(s*γ*(1-θ))) ≤ r^(-2*ζ) := by
      rw [← Real.rpow_add hr0]
      exact Real.rpow_le_rpow_of_exponent_le hr1 (by linarith)
    have h10 : 0 ≤ (n:ℝ)^2 * c₀^2 := by positivity
    calc (n:ℝ)^2 * c₀^2 * ((q:ℝ)^θ * (d^2 * (M:ℝ)^(-γ))^(1-θ) * d^(2*θ))
        = (n:ℝ)^2 * c₀^2 * ((q:ℝ)^θ * ((d^2 * (M:ℝ)^(-γ))^(1-θ) * d^(2*θ))) := by ring
      _ ≤ (n:ℝ)^2 * c₀^2 * ((C₀^θ * r^(s*(n+a)*θ)) * (d^2 * r^(-(s*γ*(1-θ))))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul h7 h8 (by positivity) (by positivity)) h10
      _ = ((n:ℝ)^2 * c₀^2 * C₀^θ) * d^2 * (r^(s*(n+a)*θ) * r^(-(s*γ*(1-θ)))) := by ring
      _ ≤ (l^2 * d^2) * r^(-2*ζ) := mul_le_mul (mul_le_mul_of_nonneg_right hl2 (sq_nonneg d)) h9
          (by positivity) (by positivity)
      _ = r^(-2*ζ) * t := by rw [hdt]; field_simp

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Ladder.Cut
end
