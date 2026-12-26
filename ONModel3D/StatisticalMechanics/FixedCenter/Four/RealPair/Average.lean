module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair.Definition
import Mathlib.Tactic

/-! The two legs in a coordinate with zero field give an unnormalized
Ising pair, at the actual amplitudes of that coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair

open MeasureTheory Function Stiffness.Predict LeeYang Large
open scoped InnerProductSpace

variable {V : Type} [Fintype V] [DecidableEq V] {N : ℕ+} {b d : Fin N}
  {J : V → V → ℝ} {h : V → SpinSpace N} {g : (V → SpinSpace N) → ℝ} {r : V → ℝ}

/-- Replace the two coordinates by their sign average, relative to the
original Boltzmann factor. -/
def factor (J : V → V → ℝ) (b : Fin N) (i k : V) (y : V → SpinSpace N) : ℝ :=
  Wick.pair J i k (coord b y) / Real.exp (Wick.energy J (coord b y))

theorem continuous_factor (J : V → V → ℝ) (b : Fin N) (i k : V) :
    Continuous (factor J b i k) :=
  ((Wick.continuous_pair i k).comp (continuous_coord b)).div
    ((Wick.continuous_energy J).comp (continuous_coord b)).rexp fun _ => (Real.exp_pos _).ne'

theorem factor_nonneg (hJ : ∀ i j, J i j = J j i) (hJ0 : ∀ i j, 0 ≤ J i j)
    (b : Fin N) (i k : V) (y : V → SpinSpace N) : 0 ≤ factor J b i k y :=
  div_nonneg (Wick.pair_nonneg hJ hJ0 i k _) (Real.exp_pos _).le

theorem factor_blind (hbd : b ≠ d) (i k : V) : Blind d (factor J b i k) := by
  intro ε y
  rw [factor, factor, coord_flip_ne hbd]

theorem factor_mul (J : V → V → ℝ) (b : Fin N) (i k : V) (y : V → SpinSpace N) :
    factor J b i k y * g y * Real.exp (action J h y) =
      Wick.pair J i k (coord b y) * g y * Real.exp (body J h b y) := by
  rw [body, Real.exp_sub, factor]
  ring

theorem average_pair (hb : ∀ i, h i b = 0) (hgb : Blind b g) (i k : V) (r : V → ℝ)
    (σ : V → Spin N) :
    Sign.average b (fun σ => (joined (r, σ) i b * joined (r, σ) k b * g (joined (r, σ))) *
      Real.exp (action J h (joined (r, σ)))) σ =
    factor J b i k (joined (r, σ)) * g (joined (r, σ)) *
      Real.exp (action J h (joined (r, σ))) := by
  let y := joined (r, σ)
  have ha (ε : V → ℤˣ) : action J h (flip b ε y) =
      Wick.energy J (Wick.signed ε (coord b y)) + body J h b y := by
    rw [← coord_flip, ← body_blind hb ε y, body]
    ring
  have hm (ε : V → ℤˣ) :
      (flip b ε y i b * flip b ε y k b * g (flip b ε y)) * Real.exp (action J h (flip b ε y)) =
      Wick.signed ε (coord b y) i * Wick.signed ε (coord b y) k *
        Real.exp (Wick.energy J (Wick.signed ε (coord b y))) * g y * Real.exp (body J h b y) := by
    rw [hgb, ha, Real.exp_add, flip_eq, flip_eq]
    simp only [Sign.unit, Wick.signed, coord]
    ring
  have hcard : (Fintype.card (V → ℤˣ) : ℝ) = 2 ^ Fintype.card V := by
    rw [Fintype.card_fun, Fintype.card_units_int]
    push_cast
    rfl
  rw [factor_mul, Sign.average, hcard, Wick.pair, Wick.average]
  simp only [joined_flip, show joined (r, σ) = y from rfl, hm, ← Finset.sum_mul]
  ring

theorem shell_pair_eq (hb : ∀ i, h i b = 0) (hc : Continuous g) (hgb : Blind b g)
    (i k : V) (r : V → ℝ) :
    shell J h (fun y => y i b * y k b * g y) r =
      shell J h (fun y => factor J b i k y * g y) r := by
  have hy : Continuous fun σ : V → Spin N => joined (r, σ) :=
    continuous_joined.comp (continuous_const.prodMk continuous_id)
  have hf : Continuous fun y : V → SpinSpace N => y i b * y k b * g y := by fun_prop
  have hfσ := (hf.comp hy).mul ((continuous_action (J := J) (h := h)).comp hy).rexp
  simp only [shell, total]
  congr 1
  refine (Sign.integral_average (a := b) hfσ).symm.trans ?_
  exact integral_congr_ae (ae_of_all _ (average_pair hb hgb i k r))

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.RealPair
end
