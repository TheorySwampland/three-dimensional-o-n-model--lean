module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood.Row

/-! The terminal exponential moment is a change of one strength.
Together with the increment estimate this bounds a prescribed label. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood

open Finset MeasureTheory PhaseDiagram Four.Stream
open Leaf (Side corner)
open Five.Angular (Flow)
open scoped Classical

variable {N : ℕ+} {V E : Type} {m : ℕ} {Δ b C K R d : ℝ}

variable {i : Side E} {k k' : Side E → ℝ} {c c' : Side E × Fin m → ℝ}

def fee (M : ℝ) := 256 * (1+M)^2

def bump (k : Side E → ℝ) (i : Side E) (a : ℝ) :=
  Arrow.scale k (Pi.single i 1) a

theorem fee_mono {M M' : ℝ} (hM : 0 ≤ M) (hle : M ≤ M') : fee M ≤ fee M' := by
  unfold fee
  gcongr

theorem bump_apply (k : Side E → ℝ) (i : Side E) (a : ℝ) :
    bump k i a i = k i * Real.exp a := by simp [bump, Arrow.scale]

theorem bump_other {l : Side E} (h : l ≠ i) (k : Side E → ℝ) (a : ℝ) :
    bump k i a l = k l := by simp [bump, Arrow.scale, Pi.single_eq_of_ne h]

variable [Fintype E]

theorem normal_bump (u v : E → V) (k : Side E → ℝ) (c : Side E × Fin m → ℝ)
    (t : E → ℝ) (n : Flow (Side E)) (i : Side E) (a : ℝ) :
    Chain.normal u v (bump k i a) c t n =
      Chain.normal u v k c t n * Real.exp (a*Arrow.total n i) := by
  rw [normal_eq, normal_eq, Chain.base, Chain.base, bump, Arrow.atom_scale, Arrow.load_single,
    mul_right_comm]

theorem Close.normal_le (h : Close Δ d i k k' c c') (u v : E → V) (t : E → ℝ)
    (n : Flow (Side E)) :
    Chain.normal u v k c t n ≤
      Real.exp (fee (Arrow.total n i)*d) * Chain.normal u v k' c' t n := by
  have hr := prod_nonneg (s := univ) fun l _ => row_nonneg h.hc n l
  have hs := Chain.base_nonneg u v h.hk' t n
  have hm : 0 ≤ (Arrow.total n i : ℝ) := by positivity
  have he : 2*d*Arrow.total n i + 192*(Arrow.total n i : ℝ)^2*d ≤ fee (Arrow.total n i)*d := by
    rw [show 2*d*Arrow.total n i + 192*(Arrow.total n i : ℝ)^2*d =
      (2*Arrow.total n i + 192*(Arrow.total n i : ℝ)^2)*d by ring]
    refine mul_le_mul_of_nonneg_right ?_ h.distance
    unfold fee
    nlinarith only [hm, sq_nonneg (Arrow.total n i : ℝ)]
  rw [normal_eq, normal_eq]
  refine (mul_le_mul (h.base_le u v t n) (h.rows_le n) hr
    (mul_nonneg hs (Real.exp_pos _).le)).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
    (mul_nonneg hs (prod_nonneg fun l _ => row_nonneg h.hc' n l)))
  rw [Real.exp_add]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Likelihood
end
