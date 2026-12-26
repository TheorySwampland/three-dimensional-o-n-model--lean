module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral.Comparison
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Compare.Attach
import Mathlib.Tactic

/-! Separate each unread transverse pendant coordinate into its conditional
mean at the base spin and centered noise. Distinct centered noises are
orthogonal even after conditioning on a fixed projection record. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral

open MeasureTheory LeeYang PhaseDiagram Moderate
open scoped Matrix

variable {I T : Type} [Fintype I] [Fintype T] {N : ℕ+} {a b : Fin N}

open Information
open Precise (Config)
open Compare (continuous_coordinate abs_coordinate_le leaf continuous_leaf response)
variable [DecidableEq T] {s h β : ℝ} {S : Finset (Vertex T)} {k : ℕ}
local notation "Λ" => DyadicTorus k

def tip (b : Fin N) (x : T) (τ : Config T N) := (τ (.inr x)).val b

def foot (b : Fin N) (x : T) (τ : Config T N) := (τ (.inl x)).val b

def drift (a b : Fin N) (s h : ℝ) (x : T) (τ : Config T N) : ℝ :=
  leaf a b s h (fun t => t.val b) (τ (.inl x))

def noise (a b : Fin N) (s h : ℝ) (S : Finset (Vertex T)) (x : T) (τ : Config T N) : ℝ :=
  if .inr x ∈ S then 0 else tip b x τ - drift a b s h x τ

def remainder (a b : Fin N) (s h : ℝ) (S : Finset (Vertex T)) (x : T) (τ : Config T N) : ℝ :=
  tip b x τ - response N * foot b x τ - noise a b s h S x τ

omit [Fintype T] [DecidableEq T] in
theorem continuous_tip (b : Fin N) (x : T) : Continuous (tip b x) :=
  (continuous_coordinate b).comp (continuous_apply _)

omit [Fintype T] [DecidableEq T] in
theorem continuous_foot (b : Fin N) (x : T) : Continuous (foot b x) :=
  (continuous_coordinate b).comp (continuous_apply _)

omit [Fintype T] [DecidableEq T] in
theorem continuous_drift (a b : Fin N) (s h : ℝ) (x : T) : Continuous (drift a b s h x) :=
  (continuous_leaf s h (continuous_coordinate b)).comp (continuous_apply _)

omit [Fintype T] in
theorem continuous_noise (a b : Fin N) (s h : ℝ) (S : Finset (Vertex T)) (x : T) :
    Continuous (noise a b s h S x) := by
  unfold noise
  by_cases hx : .inr x ∈ S
  · simp only [hx, ↓reduceIte]
    exact continuous_const
  simp only [hx, ↓reduceIte]
  exact (continuous_tip b x).sub (continuous_drift a b s h x)

omit [Fintype T] in
theorem continuous_remainder (a b : Fin N) (s h : ℝ) (S : Finset (Vertex T)) (x : T) :
    Continuous (remainder a b s h S x) :=
  ((continuous_tip b x).sub ((continuous_foot b x).const_mul _)).sub
    (continuous_noise a b s h S x)

omit [Fintype T] [DecidableEq T] in
theorem abs_drift (a b : Fin N) (s h : ℝ) (x : T) (τ : Config T N) :
    |drift a b s h x τ| ≤ 1 := by
  let u := τ (.inl x)
  have hc := Compare.continuous_weight a b s h u
  rw [drift, leaf, abs_div, abs_of_pos (Compare.weight_pos _ _ _ _ _),
    div_le_one (Compare.weight_pos _ _ _ _ _)]
  refine abs_integral_le_integral_abs.trans (integral_mono
    (Compare.sphere_integrable ((continuous_coordinate b).mul hc).abs)
    (Compare.sphere_integrable hc) fun t => ?_)
  rw [abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_of_le_one_left (Real.exp_pos _).le (abs_coordinate_le _ _)

omit [Fintype T] in
theorem abs_noise (a b : Fin N) (s h : ℝ) (S : Finset (Vertex T)) (x : T) (τ : Config T N) :
    |noise a b s h S x τ| ≤ 2 := by
  rw [noise]
  split
  · norm_num
  exact (abs_sub _ _).trans ((add_le_add (abs_coordinate_le _ _) (abs_drift a b s h x τ)).trans_eq
    (by norm_num))

theorem noise_diagonal (hab : a ≠ b) {H : Config T N → ℝ} (hH : Continuous H)
    (s h : ℝ) (S : Finset (Vertex T)) (σ : Config T N) (x : T) :
    gram (observed hab hH S σ) (noise a b s h S) x x ≤ 4 := by
  have hc := continuous_noise a b s h S x
  refine (observed hab hH S σ).le_const (hc.mul hc) fun τ => ?_
  have hx := pow_le_pow_left₀ (abs_nonneg _) (abs_noise a b s h S x τ) 2
  rw [sq_abs, sq] at hx
  exact hx.trans_eq (by norm_num)

theorem noise_orthogonal (hab : a ≠ b) (β s h : ℝ) (S : Finset (Vertex Λ)) (σ : Config Λ N)
    (x y : Λ) (hxy : x ≠ y) :
    gram (observed hab (Record.continuous_dyadicAction β a b k s h) S σ)
      (noise a b s h S) x y = 0 := by
  let E := observed hab (Record.continuous_dyadicAction β a b k s h) S σ
  let Z := noise a b s h S
  have hc := continuous_noise a b s h S x
  change E (fun τ => Z x τ * Z y τ) = 0
  by_cases hy : .inr y ∈ S
  · simp only [Z, noise, hy, ↓reduceIte, mul_zero, E.const]
  have hg (τ : Config Λ N) (u : Spin N) : Z x (Function.update τ (.inr y) u) = Z x τ := by
    simp only [Z, noise, tip, drift, Function.update_of_ne Sum.inl_ne_inr,
      Function.update_of_ne (show (Sum.inr x : Vertex Λ) ≠ .inr y from fun e => hxy (Sum.inr_injective e))]
  have he : E (fun τ => Z x τ * tip b y τ) = E (fun τ => Z x τ * drift a b s h y τ) :=
    Compare.look_leaf β (dyadicProjection k) s h (continuous_coordinate b) hc hg hab hy σ
  have hs (τ : Config Λ N) : Z x τ * Z y τ =
      Z x τ * tip b y τ - Z x τ * drift a b s h y τ := by
    simp only [Z, noise, hy, ↓reduceIte, mul_sub]
  simp only [hs]
  erw [E.sub (hc.mul (continuous_tip b y)) (hc.mul (continuous_drift a b s h y)), he, sub_self]

/-- Charge every selected pendant, including any whose reading was later skipped. -/
def tickets (ω : T → Bool) : ℝ := ∑ x, if ω x then (1:ℝ) else 0

omit [DecidableEq T] in
theorem tickets_nonneg (ω : T → Bool) : 0 ≤ tickets ω :=
  Finset.sum_nonneg fun _ _ => by split <;> norm_num

theorem remainder_le (hab : a ≠ b) (hs : 0 ≤ s) (hs' : s ≤ 1) (hh : 0 ≤ h) (hh' : h ≤ 1)
    {ω : T → Bool} (hS : S ⊆ chosen ω) (τ : Config T N) :
    ∑ x, remainder a b s h S x τ ^ 2 ≤
      (1 + |response N|)^2 * tickets ω + Fintype.card T * (2 * Real.exp 4 * (h+s))^2 := by
  have he (x : T) : remainder a b s h S x τ ^ 2 ≤
      (1 + |response N|)^2 * (if ω x then 1 else 0) + (2 * Real.exp 4 * (h+s))^2 := by
    by_cases hx : .inr x ∈ S
    · have ht : ω x = true := by simpa [chosen] using hS hx
      simp only [remainder, noise, hx, ht, ↓reduceIte, sub_zero, mul_one]
      refine le_trans ?_ (le_add_of_nonneg_right (sq_nonneg _))
      rw [← sq_abs (tip _ _ _ - _)]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        (add_le_add (abs_coordinate_le _ _)
          ((abs_mul _ _).le.trans (mul_le_of_le_one_right (abs_nonneg _)
            (abs_coordinate_le _ _))))) _
    have hv := Compare.abs_leaf_sub_le hab hs hs' hh hh' (continuous_coordinate b)
      (fun t => abs_coordinate_le t b) (τ (.inl x))
    rw [Compare.leaf_zero] at hv
    have hr : remainder a b s h S x τ = drift a b s h x τ - response N * foot b x τ := by
      simp only [remainder, noise, hx, ↓reduceIte]
      ring
    rw [hr]
    refine le_trans ?_ (le_add_of_nonneg_left (by split <;> positivity))
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv _
  refine (Finset.sum_le_sum fun x _ => he x).trans_eq ?_
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, tickets]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Spectral
end
