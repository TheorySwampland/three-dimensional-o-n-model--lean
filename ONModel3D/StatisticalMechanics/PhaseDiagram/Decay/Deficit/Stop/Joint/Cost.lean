module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Stop.Joint.Reserve

/-! Numeric conditions that can be imposed before the strength and the record radius. The
allowed error for a normalized reading pays the two powers lost on removing the clipping. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint

open Filter

/-- Loss allowed for the row tests, and for the sum over all interior stopping thresholds. -/
def fee (n : ℕ) : ℝ := (n:ℝ)^(-(1:ℝ))

/-- Error allowed for a column of a normalized reading. -/
def error (n p : ℕ) : ℝ := (n:ℝ)^(-((p:ℝ) + 4))

/-- All requirements here hold for all sufficiently large observation scales. -/
structure Room (N : ℕ+) (A κ b b₁ b₂ c c₁ : ℝ) (p n : ℕ) : Prop where
  four : 4 ≤ n
  low : 10 ≤ firstOrder κ n
  first : (2:ℝ)^(A+1) ≤ firstOrder κ n
  ratio : thickness n ^ c / pairRadius κ n ≤ 1/2
  floor : ∀ r ≥ firstOrder κ n, (r:ℝ)^(-0.03:ℝ) ≤ pairRadius κ n
  pay : 2 * N * Real.exp (-(n/(2*N:ℝ))) + 2 * (tiny κ b₁ n + tiny κ b₂ n) ≤ tiny κ b n
  keep : tiny κ b n ≤ (n:ℝ)^(-(p:ℝ))
  prior : tiny κ b n ≤ 1/8
  loss : (8 + 2/reserve κ b n) * tiny κ b n + fee n + 2 * fee n ≤ c₁/2

theorem room (N : ℕ+) (A : ℝ) {κ b b₁ b₂ c c₁ : ℝ} (hκ : 0 < κ) (hb : 0 < b)
    (hsmall : κ*b < 1) (hb₁ : b < b₁) (hb₂ : b < b₂) (hc : κ/1000 < c/2) (hc₁ : 0 < c₁)
    (p : ℕ) : ∀ᶠ n : ℕ in atTop, Room N A κ b b₁ b₂ c c₁ p n := by
  have hf : Tendsto fee atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop one_pos).comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (tiny κ b) atTop (nhds 0) := by
    have h := (reserve_tendsto hκ hb).pow 2
    rw [zero_pow (by decide : 2 ≠ 0)] at h
    simpa only [reserve_sq] using h
  have h₁ := (((reserve_tendsto hκ hb).const_mul 10).add hf).add (hf.const_mul 2)
  rw [mul_zero,add_zero,mul_zero,add_zero] at h₁
  filter_upwards [eventually_ge_atTop 4,(first_large hκ).eventually_ge_atTop 10,
    (first_large hκ).eventually_ge_atTop ⌈(2:ℝ)^(A+1)⌉₊,(ratio_small hc).eventually_le_const
      (by norm_num : (0:ℝ) < 1/2),order_floor hκ,pay_tests N hκ hb hsmall hb₁ hb₂,
    tiny_small hκ hb p,ht.eventually_le_const (by norm_num : (0:ℝ) < 1/8),
    h₁.eventually_le_const (half_pos hc₁)] with n hn hl hL hratio hfloor hp hk ht hh
  exact ⟨hn,hl,(Nat.le_ceil _).trans (Nat.cast_le.mpr hL),hratio,hfloor,hp,hk,ht,
    (add_le_add (add_le_add (cost_exterior κ b n) le_rfl) le_rfl).trans hh⟩

theorem pay_column {n : ℕ} (hn : 4 ≤ n) (p : ℕ) (x C τ : ℝ) :
    (n * x)^2 * (2 * (C*τ + error n p)) ≤ x^2 * (16 * n^2 * C * τ + (n:ℝ)^(-(p:ℝ))) / 8 := by
  have hn' : (4:ℝ) ≤ n := by exact_mod_cast hn
  have h₀ : (0:ℝ) < n := by linarith
  have h₁ : 16 * (n:ℝ)^2 * error n p ≤ (n:ℝ)^(-(p:ℝ)) := by
    have h₂ : 16 * (n:ℝ)^2 ≤ (n:ℝ)^4 := by nlinarith [sq_nonneg ((n:ℝ)^2 - 16)]
    have he : 0 ≤ error n p := by unfold error; positivity
    refine (mul_le_mul_of_nonneg_right h₂ he).trans_eq ?_
    rw [error,← Real.rpow_natCast,← Real.rpow_add h₀]
    congr 1
    push_cast
    ring
  linarith [mul_le_mul_of_nonneg_left h₁ (sq_nonneg x)]

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Joint
end
