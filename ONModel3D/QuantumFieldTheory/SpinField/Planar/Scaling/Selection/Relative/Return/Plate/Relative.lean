module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Plate.Fold
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Relative second moment on one horizontal plate. The free row
controls the cost of the restricted labels in every remaining graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet

open NonGaussian NonGaussian.Bridge
open Current.Twist.Row Current.Twist.Row.Label
open Current.Twist.Row.Aperture.Time (graph clear_small)
open Thermal.Length Thermal.Length.Arrival
open StatisticalMechanics.PhaseDiagram
open NonGaussian.Threshold (betaChi_pos free_at_chi)
open NonGaussian.Qualification (amplitude amplitude_pos)

local notation "ν₀" => XY.freeState betaChi
variable {N L t : ℕ} {q : ↥(box N) → ℝ} {z w : Site} {H e : ℝ}

def unit (t : ℕ) := (t:ℝ)^2 * amplitude ν₀ t

theorem unit_pos (ht : 1 ≤ t) : 0 < unit t :=
  mul_pos (by positivity) (amplitude_pos free_at_chi _)

theorem weak_row (hL : 12 ≤ L) (hq : Linear.Clear q (w+z) (L*t))
    (he : 0 < e)
    (hrow : ∀ u ∈ plate t z, (∑ v ∈ plate t z, twoPoint ν₀ (u-v)) ≤
        H * (plate t z).card * NonGaussian.Threshold.boxDensity ν₀ t)
    (u) (hu : u ∈ plate t z) :
    (∑ v ∈ plate t z, response (graph N) q (place N w v) (place N w u)) ≤
      (H/e) * (plate t z).card * (e * Weak.level betaChi t ^ 2) := by
  have hx (x) (hi : x ∈ plate t z) : (place N w x).val = w+x :=
    (Remote.tile_point (q := q) (π := id) hL hq (Production.close (plate_subset _ _ hi))).1
  refine le_trans ?_ ((hrow u hu).trans_eq ?_)
  · refine Finset.sum_le_sum fun v hv => ?_
    have h := response_le_twoPoint free_at_chi hq.upper (place N w v) (place N w u)
    rwa [hx _ hv,hx _ hu,add_sub_add_left_eq_sub] at h
  rw [Weak.level_sq (show betaChi ∈ Set.Ioc 0 betaChi from ⟨betaChi_pos,le_rfl⟩),
    NonGaussian.Threshold.boxDensity]
  field_simp
  rfl

private theorem combine {b g n U K X Y T : ℝ} (he : 0 < e)
    (hn : 0 < n) (hu : n ≤ 49 * (t:ℝ)^2) (hg : 0 < g)
    (hK : 0 < K) (hU : 0 ≤ U) (hb : 0 ≤ b) (hX : 0 ≤ X)
    (hp : Y * b ≤ U * n * (e*g) * X)
    (hs : T ≤ K * n * b * (X + b/(n*g) * Y)) :
    T ≤ (98*K*(1+U*e)) * ((t:ℝ)^2*b) * (X/2) := by
  have hy : b/(n*g) * Y ≤ U*e*X := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity),mul_comm b]
    exact hp.trans_eq (by ring)
  refine hs.trans ((mul_le_mul_of_nonneg_left (add_le_add_right hy _)
    (show 0 ≤ K*n*b by positivity)).trans ?_)
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu hK.le) hb)
      (by positivity : 0 ≤ X+U*e*X)).trans_eq (by ring)

theorem relative :
    ∃ L : ℕ, 12 ≤ L ∧ ∃ C > (0:ℝ), ∀ t : ℕ, 1 ≤ t →
      ∀ (N : ℕ) (w z : Site) (q : ↥(box N) → ℝ), Linear.Clear q (w+z) (L*t) →
      ∀ x y : ↥(box N),
        let T := clock q (plate t z) (place N w)
        Chain.see (graph N) q x y (fun r => T r ^ 2) ≤
          C * unit t * Chain.see (graph N) q x y T := by
  obtain ⟨F,hF,hf⟩ := Point.harmonic free_at_chi
  obtain ⟨H,hH,hrow⟩ := row free_at_chi
  obtain ⟨e,he,k,hk,L,hL,hw⟩ := Diagonal.uniform
    (by norm_num : (0:ℝ) ≤ 3/2) (by norm_num) hF
  obtain ⟨M,_,K,hK,hs⟩ := square
  let U := 128*k*Diagonal.foldCost k*(H/e)
  have huu := Diagonal.foldCost_pos hk
  have hk' := zero_lt_one.trans_le hk
  have hH' := zero_lt_one.trans_le hH
  have hU : 0 ≤ U := by unfold U; positivity
  refine ⟨max L M,hL.trans (le_max_left ..),98*K*(1+U*e),by positivity,?_⟩
  intro t ht N w z q hq x y T
  have hc := clear_small hq (Nat.mul_le_mul_right t (le_max_left L M))
  have hl := (hw k le_rfl L le_rfl).1 Label.critical t ht (hf t) N w z q hc
    (Jump.tile t z) (Finset.Subset.refl _) (Moment.points ht z).1
  have hp := folded hl (plate_subset t z) (div_pos hH' he).le
    (weak_row hL hc he (hrow t ht z)) x y
  have hd : 0 ≤ diagonal (graph N) q (plate t z) (place N w) x y :=
    Finset.sum_nonneg fun _ _ => four_nonneg ..
  have hn : 0 < ((plate t z).card:ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr (plate_nonempty t z))
  have hg : 0 < Weak.level betaChi t ^ 2 :=
    sq_pos_of_pos (Weak.level_pos (in_band Label.critical.property) ht)
  unfold T
  rw [first_moment _ _ _ _ _ _ hq.nonneg]
  exact combine he hn (plate_size ht z).2 hg hK hU (amplitude_pos free_at_chi t).le hd hp
    (hs t ht N w z q (clear_small hq (Nat.mul_le_mul_right _ (le_max_right ..))) x y)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Sheet
end
