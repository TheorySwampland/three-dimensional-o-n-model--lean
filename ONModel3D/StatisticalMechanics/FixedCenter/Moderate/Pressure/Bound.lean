module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure.Volume
import ONModel3D.StatisticalMechanics.LayerBridge.Capacity.Identity
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-! The slopes of the level and of the excess are bounded by the spread, and the excess
lies between two powers of the level, moderate.md, section 6. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (mean_const_mul mean_sub mean_add mean_const mean_mono variance_nonneg
  covariance_sub)
open Large.Response (covariance_sq_le)
open Compare (continuous_coord)

variable {N : ℕ+} {β : ℝ} {a b c : Fin N} {k : ℕ} {s h : ℝ}

theorem covariance_const {I : Type} [Fintype I] {H F : (I → Spin N) → ℝ} (hH : Continuous H)
    (t : ℝ) : covariance H F (fun _ => t) = 0 := by
  have h1 : (fun σ => F σ * t) = fun σ => t * F σ := funext fun σ => mul_comm _ _
  rw [covariance, h1, mean_const_mul, mean_const hH]
  ring

theorem covariance_finset {I L : Type} [Fintype I] {H F : (I → Spin N) → ℝ} (hH : Continuous H)
    (hF : Continuous F) (S : Finset L) {G : L → (I → Spin N) → ℝ} (hG : ∀ l, Continuous (G l)) :
    covariance H F (fun σ => ∑ l ∈ S, G l σ) = ∑ l ∈ S, covariance H F (G l) := by
  simp only [covariance, Finset.mul_sum]
  rw [mean_finset (F := fun l σ => F σ * G l σ) hH S fun l => hF.mul (hG l),
    mean_finset hH S hG, Finset.mul_sum, Finset.sum_sub_distrib]

/-- The total planar length is the volume minus the outer squares. -/
theorem covariance_plane {F : (Vertex (DyadicTorus k) → Spin N) → ℝ} (hF : Continuous F)
    (hab : a ≠ b) : covariance (dyadicAction β a b k s h) F (plane a b) =
      -∑ j ∈ outer a b, covariance (dyadicAction β a b k s h) F (square j) := by
  have hH := continuous_dyadic β a b k s h
  rw [show plane (T := DyadicTorus k) a b = fun σ =>
      (Fintype.card (DyadicTorus k) : ℝ) - ∑ j ∈ outer a b, square j σ from
    funext (plane_eq hab), covariance_sub hH hF continuous_const
      (continuous_finsetSum _ fun j _ => continuous_square j), covariance_const hH,
    covariance_finset hH hF _ continuous_square, zero_sub]

theorem spread_nonneg (c : Fin N) : 0 ≤ spread β a b c k s h :=
  div_nonneg (variance_nonneg (continuous_dyadic β a b k s h) (continuous_square c))
    (Nat.cast_nonneg _)

theorem variance_square (hc : c ∈ outer a b) {j : Fin N} (hj : j ∈ outer a b) :
    covariance (dyadicAction β a b k s h) (square j) (square j) =
      volume k * spread β a b c k s h := by
  have h1 : covariance (dyadicAction β a b k s h) (square j) (square j) =
      covariance (dyadicAction β a b k s h) (square c) (square c) :=
    covariance_square_swap (mem_outer.mp hj).1 (mem_outer.mp hc).1
      (.inr ⟨(mem_outer.mp hj).2, (mem_outer.mp hc).2⟩)
  rw [h1, spread, mul_comm]
  exact (div_mul_cancel₀ _ (volume_pos k).ne').symm

theorem outer_le (hab : a ≠ b) : ((outer a b).card : ℝ) ≤ (N : ℕ) := by
  rw [card_outer hab]
  linarith

/-- The slope of the excess in the anisotropy. -/
theorem excess_slope_plane (hab : a ≠ b) (hc : c ∈ outer a b) :
    -((N : ℕ) / volume k * covariance (dyadicAction β a b k s h) (square c) (plane a b)) ≤
      (N : ℕ) ^ 2 * spread β a b c k s h := by
  have hH := continuous_dyadic β a b k s h
  have hV := volume_pos k
  have hS := spread_nonneg (β := β) (a := a) (b := b) (k := k) (s := s) (h := h) c
  have h1 (j : Fin N) (hj : j ∈ outer a b) :
      covariance (dyadicAction β a b k s h) (square c) (square j) ≤
        volume k * spread β a b c k s h := by
    refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
    refine (covariance_sq_le hH (continuous_square c) (continuous_square j)).trans_eq ?_
    rw [variance_square hc hc, variance_square hc hj, sq]
  have h2 : ∑ j ∈ outer a b, covariance (dyadicAction β a b k s h) (square c) (square j) ≤
      (N : ℕ) * (volume k * spread β a b c k s h) := by
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (outer_le hab) (by positivity)
  rw [covariance_plane (continuous_square c) hab, mul_neg, neg_neg]
  calc
    _ ≤ (N : ℕ) / volume k * ((N : ℕ) * (volume k * spread β a b c k s h)) := by gcongr
    _ = _ := by field_simp

namespace Elementary

variable (E : Elementary β a b c)
include E

theorem level_nonneg (hs : 0 ≤ s) (hh : 0 < h) : 0 ≤ level β a b k s h := by
  have h1 := (variance_nonneg (continuous_dyadic β a b k s h)
    (continuous_field a)).trans (E.variance k s h hs hh)
  have h2 : 0 ≤ volume k * level β a b k s h := by
    have := mul_nonneg h1 hh.le
    rwa [div_mul_cancel₀ _ hh.ne'] at this
  exact nonneg_of_mul_nonneg_right h2 (volume_pos k)

/-- The mixed variance of the field and one outer square. -/
theorem abs_mixed_le (hs : 0 ≤ s) (hh : 0 < h) (hc : c ∈ outer a b) {j : Fin N}
    (hj : j ∈ outer a b) : |covariance (dyadicAction β a b k s h) (field a) (square j)| ≤
      volume k * √(h * level β a b k s h * spread β a b c k s h) / h := by
  have hH := continuous_dyadic β a b k s h
  have hV := volume_pos k
  have hS := spread_nonneg (β := β) (a := a) (b := b) (k := k) (s := s) (h := h) c
  have hM := E.level_nonneg (k := k) hs hh
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  refine (covariance_sq_le hH (continuous_field a) (continuous_square j)).trans ?_
  rw [variance_square hc hj, div_pow, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ volume k * level β a b k s h / h * (volume k * spread β a b c k s h) := by
      refine mul_le_mul_of_nonneg_right (E.variance k s h hs hh) (by positivity)
    _ = _ := by field_simp

/-- The slope of the excess in the field. -/
theorem excess_slope_field (hs : 0 ≤ s) (hh : 0 < h) (hc : c ∈ outer a b) :
    |-((N : ℕ) / volume k * covariance (dyadicAction β a b k s h) (square c) (field a))| ≤
      (N : ℕ) ^ 2 * √(h * level β a b k s h * spread β a b c k s h) / h := by
  have hV := volume_pos k
  have h1 := E.abs_mixed_le (k := k) hs hh hc hc
  have hN : (1 : ℝ) ≤ (N : ℕ) := by exact_mod_cast N.pos
  rw [covariance_comm, abs_neg, abs_mul, abs_of_nonneg (by positivity)]
  calc
    _ ≤ (N : ℕ) / volume k *
        (volume k * √(h * level β a b k s h * spread β a b c k s h) / h) := by gcongr
    _ = (N : ℕ) * √(h * level β a b k s h * spread β a b c k s h) / h := by field_simp
    _ ≤ _ := by gcongr; exact le_self_pow₀ hN (by norm_num)

/-- The slope of the level in the anisotropy. -/
theorem level_slope_plane (hs : 0 ≤ s) (hh : 0 < h) (hab : a ≠ b) (hc : c ∈ outer a b) :
    h * |covariance (dyadicAction β a b k s h) (field a) (plane a b) / volume k| ≤
      (N : ℕ) ^ 2 * √(h * level β a b k s h * spread β a b c k s h) := by
  have hV := volume_pos k
  have hN : (1 : ℝ) ≤ (N : ℕ) := by exact_mod_cast N.pos
  have h2 : |covariance (dyadicAction β a b k s h) (field a) (plane a b)| ≤
      (N : ℕ) * (volume k * √(h * level β a b k s h * spread β a b c k s h) / h) := by
    rw [covariance_plane (continuous_field a) hab, abs_neg]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _ fun j hj => E.abs_mixed_le hs hh hc hj).trans ?_
    rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (outer_le hab) (by positivity)
  rw [abs_div, abs_of_pos hV]
  calc
    _ ≤ h * ((N : ℕ) * (volume k * √(h * level β a b k s h * spread β a b c k s h) / h) /
        volume k) := by gcongr
    _ = (N : ℕ) * √(h * level β a b k s h * spread β a b c k s h) := by field_simp
    _ ≤ _ := by gcongr; exact le_self_pow₀ hN (by norm_num)

omit E in
theorem excess_split (β : ℝ) (a b c : Fin N) (k : ℕ) (s h : ℝ) : excess β a b c k s h =
    mean (dyadicAction β a b k s h) (fun σ => (σ (.inr 0)).val a ^ 2 - (σ (.inr 0)).val b ^ 2) +
      2 * mean (dyadicAction β a b k s h)
        (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) := by
  have hq (j : Fin N) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
    (σ (.inr 0)).val j ^ 2 := (continuous_coord _ j).pow 2
  rw [← mean_const_mul]
  refine Eq.trans ?_ (mean_add _ ((hq a).sub (hq b)) (((hq b).sub (hq c)).const_mul 2)
    (continuous_dyadic β a b k s h))
  refine congrArg _ (funext fun σ => ?_)
  simp only [planar]
  ring

theorem level_pow_le (hs : 0 ≤ s) (hh : 0 < h) :
    level β a b k s h ^ 4 ≤ excess β a b c k s h := by
  have hq (j : Fin N) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
    (σ (.inr 0)).val j ^ 2 := (continuous_coord _ j).pow 2
  have h1 := E.hidden k s h hs hh
  rw [excess_split, mean_sub _ (hq b) (hq c) (continuous_dyadic β a b k s h)]
  linarith [E.lower k s h hs hh]

theorem excess_le (hs : 0 ≤ s) (hh : 0 < h) : excess β a b c k s h ≤ level β a b k s h ^ 2 +
    2 * mean (dyadicAction β a b k s h)
      (fun σ => (σ (.inr 0)).val b ^ 2 - (σ (.inr 0)).val c ^ 2) := by
  rw [excess_split]
  linarith [E.upper k s h hs hh]

/-- Without anisotropy the axis `b` is an outer axis. -/
theorem excess_le_sq (hh : 0 < h) (hab : a ≠ b) (hc : c ∈ outer a b) :
    excess β a b c k 0 h ≤ level β a b k 0 h ^ 2 := by
  have hq (j : Fin N) : Continuous fun σ : Vertex (DyadicTorus k) → Spin N =>
    (σ (.inr 0)).val j ^ 2 := (continuous_coord _ j).pow 2
  have h1 : mean (dyadicAction β a b k 0 h) (fun σ => (σ (.inr 0)).val b ^ 2) =
      mean (dyadicAction β a b k 0 h) fun σ => (σ (.inr 0)).val c ^ 2 :=
    mean_square_swap hab.symm (mem_outer.mp hc).1 (.inl rfl)
  have h2 := E.excess_le (k := k) le_rfl hh
  rw [mean_sub _ (hq b) (hq c) (continuous_dyadic β a b k 0 h), h1] at h2
  linarith

end Elementary

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Pressure
end
