module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Record
public import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Ring

/-! The limiting centered scalar sector. At a conformal subsequential
limit the transfer over one dyadic step is self-adjoint. Its eigenvalue
on the reference is the reciprocal of the limiting backward ratio.
The spectral gap is only used on the perpendicular scalar subspace. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter
open scoped InnerProductSpace Topology

structure Channel (b q : ℝ) where
  F : Type
  [group : NormedAddCommGroup F]
  [ip : InnerProductSpace ℝ F]
  T : F →L[ℝ] F
  sector : Submodule ℝ F
  e : F
  unit : ‖e‖ = 1
  first : T e = b⁻¹ • e
  symmetric : ∀ x y, ⟪T x,y⟫_ℝ = ⟪x,T y⟫_ℝ
  r : ℝ
  nonneg : 0 ≤ r
  gap : r * (q*b) < 1
  contract : ∀ x ∈ sector, ⟪x,e⟫_ℝ = 0 → ‖T x‖ ≤ r * ‖x‖

attribute [instance] Channel.group Channel.ip

namespace Channel

variable {b q K : ℝ} (p : Channel b q) {w : ℕ → p.F}

/-- `w m` is the prediction at radius `2^(-m)` moved to the unit sphere. -/
structure Compatible (p : Channel b q) (w : ℕ → p.F) : Prop where
  mem : ∀ m, w m ∈ p.sector
  step : ∀ m, p.T (w (m+1)) = w m

theorem annihilate (hb : 0 < b) (hq : 0 < q)
    (hw : p.Compatible w) (ho : ⟪w 0,p.e⟫_ℝ = 0)
    (hcap : ∀ m : ℕ, ‖w m‖ ≤ K * (q*b)^m) : w 0 = 0 := by
  have hor (m : ℕ) : ⟪w m,p.e⟫_ℝ = 0 := by
    induction m with
    | zero => exact ho
    | succ m ih =>
      rw [← hw.step m, p.symmetric, p.first, real_inner_smul_right] at ih
      exact (mul_eq_zero.mp ih).resolve_left (inv_ne_zero hb.ne')
  have hdec (m : ℕ) : ‖w 0‖ ≤ p.r^m * ‖w m‖ := by
    induction m with
    | zero => simp
    | succ m ih =>
      refine ih.trans ?_
      rw [pow_succ, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        ((congrArg norm (hw.step m).symm).trans_le (p.contract _ (hw.mem _) (hor _)))
        (pow_nonneg p.nonneg m)
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (mul_nonneg p.nonneg (mul_pos hq hb).le) p.gap).const_mul K
  rw [mul_zero] at ht
  apply norm_le_zero_iff.mp
  refine ge_of_tendsto' ht fun m => (hdec m).trans ?_
  refine (mul_le_mul_of_nonneg_left (hcap m) (pow_nonneg p.nonneg _)).trans_eq ?_
  rw [mul_pow]
  ring

end Channel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The backward ratio at a fixed number of steps uses the actual
reference norm, including its slowly varying factor. -/
def Ratios (R : ℕ → Row E) (i k : ℕ → ℕ) (b : ℝ) : Prop :=
  ∀ m, Tendsto (fun n => (R (i n)).D (k n-m) / (R (i n)).D (k n)) atTop (𝓝 (b^m))

def Reference (R : ℕ → Row E) (s : Rate) (J : ℕ → ℕ) : Prop :=
  ∀ (i k : ℕ → ℕ), Tendsto i atTop atTop → Tendsto k atTop atTop →
    (∀ n, k n ≤ J (i n)) →
    ∃ (v : ℕ → ℕ) (b : ℝ), StrictMono v ∧ 0 < b ∧ b < s.B ∧
      Ratios R (i ∘ v) (k ∘ v) b

/-- The norm at the unit radius and the mixed pairing are retained.
At smaller radii a weak limit suffices and the upper bound may be read a
fixed number of levels further in. -/
structure Matches (R : ℕ → Row E) (i k : ℕ → ℕ) (W : ℕ → E) {b q : ℝ}
    (p : Channel b q) (w : ℕ → p.F) (loss : ℕ) (l : Filter ℕ) : Prop where
  active : l.NeBot
  late : l ≤ atTop
  compatible : p.Compatible w
  norm : Tendsto (fun n => ‖(R (i n)).P (k n) (W n)‖) l (𝓝 ‖w 0‖)
  bound : ∀ (m : ℕ) (c : ℝ),
    (∀ᶠ n in l, ‖(R (i n)).P (k n-(m+loss)) (W n)‖ ≤ c) → ‖w m‖ ≤ c
  pairing : Tendsto (fun n =>
      ⟪(R (i n)).P (k n) (W n),(R (i n)).P (k n) (R (i n)).U⟫_ℝ / (R (i n)).D (k n))
    l (𝓝 ⟪w 0,p.e⟫_ℝ)

/-- Compactness input for signed tests with the finite-moment starting
bounds. No decay beyond the crude power `B*q` is required of the tests
in this hypothesis. -/
def Extracts (R : ℕ → Row E) (s : Rate) (J : ℕ → ℕ) (test : ℕ → E → Prop) : Prop :=
  ∀ (i k : ℕ → ℕ) (V W : ℕ → E) (b : ℝ),
    Tendsto i atTop atTop → Tendsto k atTop atTop →
    (∀ n, s.t ≤ k n ∧ k n ≤ J (i n)) →
    (∀ n, test (i n) (V n)) →
    (∀ n, (R (i n)).Controlled s (V n) (W n) (k n)) →
    (∀ n, ‖(R (i n)).P (k n) (W n)‖ = 1) →
    0 < b → b < s.B → Ratios R i k b →
    ∃ (v : ℕ → ℕ) (p : Channel b s.q) (w : ℕ → p.F) (loss : ℕ) (l : Filter ℕ),
      StrictMono v ∧ Matches R (i ∘ v) (k ∘ v) (W ∘ v) p w loss l

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
end
