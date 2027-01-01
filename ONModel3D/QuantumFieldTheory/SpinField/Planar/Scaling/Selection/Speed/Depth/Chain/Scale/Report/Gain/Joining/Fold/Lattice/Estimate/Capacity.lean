module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lattice.Estimate.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Fit translated tests and their stencils in a single exponentially larger exterior panel. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice

open Filter Real Meet
variable {l : Filter ℕ} {a : ℕ → ℝ} {L D d t E : ℝ} {m B C M K n j N W : ℕ}

theorem capacity (ha : PositiveScale l a) (B m K W : ℕ) (hw : B+1 ≤ W) :
    ∀ᶠ s in l, ∀ n j : ℕ, (n:ℝ) ≤ exp (B*window a s) → (j:ℝ) ≤ exp (B*window a s) →
      let N := ⌈exp (((2*W:ℕ):ℝ)*window a s)⌉₊
      j+m+n ≤ N/2 ∧ K*(n+j+m+2) ≤ N ∧
      ((n+j+m+2:ℕ):ℝ)/((N/4:ℕ):ℝ) ≤ exp (-(W*window a s)) := by
  filter_upwards [ha.large,ha.window_top.eventually_ge_atTop (((K:ℝ)+8)*(m+4))]
    with s hL hE n j hn hj
  intro N
  let L := window a s
  have h₀ : 0 ≤ L := zero_le_one.trans hL
  have h₁ : 1 ≤ exp (B*L) := one_le_exp_iff.mpr (by positivity)
  have hb : ((K:ℝ)+8)*(m+4) ≤ exp L := hE.trans (by linarith [add_one_le_exp L])
  have hd : ((n+j+m+2:ℕ):ℝ) ≤ (m+4:ℝ)*exp (B*L) := by
    push_cast
    dsimp only [L] at *
    nlinarith only [hn,hj,h₁,mul_le_mul_of_nonneg_left h₁ (Nat.cast_nonneg (α := ℝ) m)]
  have hc : ((K:ℝ)+8)*((n+j+m+2:ℕ):ℝ) ≤ exp (W*L) := by
    refine (mul_le_mul_of_nonneg_left hd (by positivity : 0 ≤ (K:ℝ)+8)).trans ?_
    rw [← mul_assoc]
    exact growth (exp_pos _).le hL hw le_rfl hb
  have hN : exp (((2*W:ℕ):ℝ)*L) ≤ N := Nat.le_ceil _
  have hx : (K+8)*(n+j+m+2) ≤ N := by
    have hW : (W:ℝ) ≤ ((2*W:ℕ):ℝ) := by exact_mod_cast (show W ≤ 2*W by omega)
    exact_mod_cast hc.trans ((exp_le_exp.mpr (mul_le_mul_of_nonneg_right hW h₀)).trans hN)
  rw [add_mul] at hx
  refine ⟨by omega,by omega,ratio hL ?_ hN ?_⟩
  · exact (mul_le_mul_of_nonneg_right (by simp : (8:ℝ) ≤ K+8) (Nat.cast_nonneg _)).trans hc
  exact_mod_cast (show 1 ≤ n+j+m+2 by omega)

theorem accuracy {s : ℕ} (hp : 0 < a s) (M : ℕ) :
    exp (-(M * window a s)) ≤ a s^M := by
  refine (exp_le_exp.mpr ?_).trans_eq (show exp ((M:ℝ)*log (a s)) = a s^M by
    rw [exp_natCast_mul,exp_log hp])
  unfold window
  linarith only [Nat.cast_nonneg (α := ℝ) M]

theorem absorb (ha : PositiveScale l a) (D : ℝ) (M : ℕ) :
    ∀ᶠ s in l, D*a s^(M+1) ≤ a s^M := by
  have h := ha.zero.const_mul D
  rw [mul_zero] at h
  filter_upwards [ha.pos,h.eventually_le_const zero_lt_one] with s hp hs
  rw [pow_succ',← mul_assoc]
  exact mul_le_of_le_one_left (by positivity) hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Lattice
end
