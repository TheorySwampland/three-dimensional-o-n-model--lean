module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Exponential cutoff and dyadic depth for the slit. At
preparation scale s the logarithmic costs have degree sixteen.
The common threshold may therefore be taken of degree eight. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price

open Real

def budget : ℝ := 1 + 8*2^16
def loss (s : ℝ) := budget*s^16

theorem loss_pos {s : ℝ} (hs : 1 ≤ s) : 0 < loss s := by
  unfold loss budget
  have := zero_lt_one.trans_le hs
  positivity

structure Mesh (b d E ε s A : ℝ) where
  t : ℝ
  l : ℕ
  pos : 0 < t
  fine : 100*t ≤ b*d
  room : 6*t < ε*(b*d)
  radical : (6*t/(b*d))^((1:ℝ)/2) ≤ exp (-(loss s))
  high : 22*d < 2^l*t
  test : E*(1+(l:ℝ)) + loss s ≤ (A*s^8)^2

variable {b d E ε s A : ℝ}

private theorem resolution (hs : 1 ≤ s) :
    ∃ m : ℕ, exp (2*loss s) ≤ (2:ℝ)^m ∧ (m:ℝ) ≤ 2*loss s/log 2+1 := by
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  let m := ⌈2*loss s/log 2⌉₊
  have hl := loss_pos hs
  refine ⟨m,?_,(Nat.ceil_lt_add_one (by positivity)).le⟩
  rw [← log_le_log_iff (exp_pos _) (by positivity),log_exp,log_pow]
  exact (div_le_iff₀ hp).mp (Nat.le_ceil _)

private theorem depth (hE : 0 < E) (n : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℝ, 1 ≤ s → ∃ m : ℕ, exp (2*loss s) ≤ (2:ℝ)^m ∧
      E*(1+((n+m:ℕ):ℝ)) + loss s ≤ (A*s^8)^2 := by
  let U := 2+(n:ℝ)+2*budget/log 2
  let A := E*U+budget
  have hp := log_pos (by norm_num : (1:ℝ) < 2)
  have hb : 1 ≤ budget := by unfold budget; norm_num
  have hb' := zero_lt_one.trans_le hb
  have hu : 0 ≤ U := by unfold U; positivity
  have ha : 1 ≤ A := hb.trans (le_add_of_nonneg_left (mul_nonneg hE.le hu))
  refine ⟨A,ha,?_⟩
  intro s hs
  obtain ⟨m,hm,hm'⟩ := resolution hs
  have hm₁ : 1+((n+m:ℕ):ℝ) ≤ U*s^16 := by
    unfold U
    unfold loss at hm'
    push_cast
    rw [show 2* (budget*s^16)/log 2 = (2*budget/log 2)*s^16 by ring] at hm'
    linarith only [hm',mul_le_mul_of_nonneg_left (one_le_pow₀ hs (n := 16))
      (by positivity : 0 ≤ 2+(n:ℝ))]
  refine ⟨m,hm,?_⟩
  calc
    _ ≤ E*(U*s^16) + loss s := add_le_add (mul_le_mul_of_nonneg_left hm₁ hE.le) le_rfl
    _ = A*s^16 := by unfold loss A; ring
    _ ≤ A^2*s^16 := mul_le_mul_of_nonneg_right
      (by simpa using pow_le_pow_right₀ ha (by decide : 1 ≤ 2)) (by positivity)
    _ = _ := by ring

theorem parameters (hb : 0 < b) (hE : 0 < E) (he : 0 < ε) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ s : ℝ, 1 ≤ s → ∀ d : ℝ, 0 < d → Nonempty (Mesh b d E ε s A) := by
  let σ := min (ε/12) (1/100)
  have hp : 0 < σ := lt_min (by positivity) (by norm_num)
  have h₀ : 100*σ ≤ 1 := by linarith only [show σ ≤ 1/100 from min_le_right ..]
  have h₁ : 6*σ < ε := by linarith only [he,show σ ≤ ε/12 from min_le_left ..]
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (22/(σ*b)) (by norm_num : (1:ℝ) < 2)
  rw [div_lt_iff₀ (by positivity)] at hn
  obtain ⟨A,hA,h⟩ := depth hE n
  refine ⟨A,hA,?_⟩
  intro s hs d hd
  obtain ⟨m,hm,hL⟩ := h s hs
  let t := σ*(b*d) * exp (-(2*loss s))
  have h₂ : t ≤ σ*(b*d) := mul_le_of_le_one_right (by positivity)
    (exp_le_one_iff.mpr (by linarith only [loss_pos hs]))
  refine ⟨⟨t,n+m,by unfold t; positivity,?_,?_,?_,?_,hL⟩⟩
  · linarith only [h₂,mul_le_mul_of_nonneg_right h₀ (by positivity : 0 ≤ b*d)]
  · linarith only [h₂,mul_lt_mul_of_pos_right h₁ (by positivity : 0 < b*d)]
  · rw [← sqrt_eq_rpow,sqrt_le_iff,pow_two,← exp_add,← two_mul,mul_neg]
    refine ⟨(exp_pos _).le,?_⟩
    rw [div_le_iff₀ (by positivity)]
    unfold t
    linarith only [mul_le_mul_of_nonneg_right (show 6*σ ≤ 1 by linarith only [hp,h₀])
      (by positivity : 0 ≤ (b*d)*exp (-(2*loss s)))]
  rw [pow_add]
  calc
    _ < 2^n*(σ*b)*d := mul_lt_mul_of_pos_right hn hd
    _ = 2^n*exp (2*loss s)*t := by unfold t; rw [exp_neg]; field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hm (by positivity))
      (by unfold t; positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Read.Price
end
