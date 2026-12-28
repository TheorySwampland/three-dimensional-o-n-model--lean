module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight.Room
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Linarith

/-! The two geometric means used for the actual depth and the
retained graph complexity. The integer rounding is included. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight

open Asymptotics Real Filter Finset

variable {ι : Type*} {l : Filter ι} {x y K w : ι → ℝ}

theorem intermediate (h : x =o[l] y) (hx : ∀ᶠ s in l, 0 ≤ x s)
    (hy : ∀ᶠ s in l, 0 ≤ y s) :
    (x =o[l] fun s => √(y s * x s)) ∧ ((fun s => √(y s * x s)) =o[l] y) := by
  have h₁ := (h.mul_isBigO (isBigO_refl x l)).sqrt
    (show 0 ≤ᶠ[l] fun s => y s * x s from
      (hy.and hx).mono fun _ hs => mul_nonneg hs.1 hs.2)
  have h₂ := ((isBigO_refl y l).mul_isLittleO h).sqrt
    (show 0 ≤ᶠ[l] fun s => y s * y s from
      Eventually.of_forall fun s => mul_self_nonneg (y s))
  refine ⟨h₁.congr' ?_ EventuallyEq.rfl, h₂.congr' EventuallyEq.rfl ?_⟩
  · filter_upwards [hx] with s hs
    exact Real.sqrt_mul_self hs
  · filter_upwards [hy] with s hs
    exact Real.sqrt_mul_self hs

theorem rounded (h : x =o[l] y) (hx : ∀ᶠ s in l, 1 ≤ x s)
    (hy : ∀ᶠ s in l, 0 ≤ y s) :
    (x =o[l] fun s => (⌊y s⌋₊ : ℝ)) ∧ ((fun s => (⌊y s⌋₊ : ℝ)) =O[l] y) := by
  constructor
  · apply h.trans_isBigO
    apply IsBigO.of_bound 2
    filter_upwards [h.bound zero_lt_one, hx, hy] with s hs hu hv
    rw [one_mul, Real.norm_of_nonneg hv] at hs
    rw [Real.norm_of_nonneg hv, Real.norm_of_nonneg (Nat.cast_nonneg _)]
    have h₁ : 1 ≤ y s := hu.trans ((le_abs_self _).trans hs)
    have h₂ : (1:ℝ) ≤ ⌊y s⌋₊ := Nat.one_le_cast.mpr ((Nat.one_le_floor_iff _).mpr h₁)
    linarith only [Nat.lt_floor_add_one (y s), h₂]
  apply IsBigO.of_norm_eventuallyLE
  filter_upwards [hy] with s hs
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _)]
  exact Nat.floor_le hs

/-- The actual integer depth is fixed by the speed window and the
available number of layers. -/
def actual (w K : ι → ℝ) (s : ι) := ⌊√(K s * window w s)⌋₊

/-- The graph threshold is smaller than the actual depth and larger
than every fixed multiple of the speed window. -/
def threshold (w K : ι → ℝ) (s : ι) := √(actual w K s * window w s)

theorem separation (hw : PositiveScale l w) (hK : ∀ᶠ s in l, 0 ≤ K s)
    (h : window w =o[l] K) :
    (window w =o[l] threshold w K) ∧
    (threshold w K =o[l] fun s => (actual w K s : ℝ)) ∧
    ((fun s => (actual w K s : ℝ)) =o[l] K) := by
  have hn := hw.large.mono fun _ hs => zero_le_one.trans hs
  obtain ⟨hu, hv⟩ := intermediate h hn hK
  obtain ⟨h₁,h₂⟩ := rounded hu hw.large (Eventually.of_forall fun _ => Real.sqrt_nonneg _)
  obtain ⟨h₃,h₄⟩ := intermediate h₁ hn (Eventually.of_forall fun _ => Nat.cast_nonneg _)
  exact ⟨h₃, h₄, h₂.trans_isLittleO hv⟩

variable {E : Type*} [NormedAddCommGroup E] {z : ι → E} {M : ℕ}

theorem window_le (h : Small l z w) (hw : ∀ᶠ s in l, 0 < w s) (hM : 0 < M) :
    window (scale z w M) =O[l] window w := by
  apply IsBigO.of_bound (M:ℝ)
  filter_upwards [hw, (h.positive hw hM).large] with s hp hl
  rw [Real.norm_of_nonneg (zero_le_one.trans hl)]
  have hu := Real.log_le_log (pow_pos hp M)
    (show w s ^ M ≤ scale z w M s by exact le_add_of_nonneg_left (norm_nonneg _))
  rw [Real.log_pow] at hu
  have hm : (1:ℝ) ≤ M := Nat.one_le_cast.mpr hM
  apply le_trans _ (mul_le_mul_of_nonneg_left (le_abs_self _) (Nat.cast_nonneg M))
  unfold window
  linarith only [hm, hu]

theorem room (h : Small l z w) (hw : ∀ᶠ s in l, 0 < w s) (hM : 0 < M)
    (hK : ∀ᶠ s in l, 0 ≤ K s) (hk : window w =o[l] K) :
    Room l (scale z w M) (threshold w K) (actual w K) := by
  obtain ⟨h₁,h₂,_⟩ := separation ⟨hw, h.speed⟩ hK hk
  exact Room.of_little (h.positive hw hM) ((window_le h hw hM).trans_isLittleO h₁) h₂
    (Eventually.of_forall fun _ => Real.sqrt_nonneg _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Weight
