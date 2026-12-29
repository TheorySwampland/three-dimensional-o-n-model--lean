module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Corner.Truncate
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Truncate each finite-graph covariance at a multiple of its
eighth-moment scale. The first moment is charged to the ordinary
bridge avoiding the pins. Summing the two colors at each endpoint
and integrating both panel precisions leaves a factor of two. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost

open MeasureTheory StatisticalMechanics Finset
open Equator.Window.Bridge (Channel reports panel panel_sq)
open Equator.Window.Ramp (Panel)
open NonGaussian.Bridge.Prediction (misses)
open scoped Classical

variable {I E K : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K]

theorem second (A : Channel I K) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)
    (i j : Fin 2) (a b : I) {U H : ℝ} (hu : 0 < U) (hh : 1 ≤ H)
    (he : A.moment g S i j a b 8 ≤ U^8) :
    A.moment g S i j a b 2 ≤ H * U * (misses g S a b).toReal + U^2 / H^6 := by
  have hH : 0 < H := zero_lt_one.trans_le hh
  have h₁ : A.moment g S i j a b 1 ≤ (misses g S a b).toReal := by
    linarith only [A.first g S i j a b,
      show 0 ≤ (misses g S a b).toReal from ENNReal.toReal_nonneg]
  refine (Equator.Arm.Opening.Guard.Corner.second_cut A g S i j a b (mul_pos hH hu)).trans
    (add_le_add (mul_le_mul_of_nonneg_left h₁ (mul_pos hH hu).le) ?_)
  refine (div_le_div_of_nonneg_right he (by positivity : 0 ≤ (H*U)^6)).trans_eq ?_
  field_simp

theorem information {Λ P Q : Finset Site} {L R : Panel}
    (l : L.support ⊆ Λ) (r : R.support ⊆ Λ) (Y : Channel ↥Λ K)
    (g : NonGaussian.Bridge.Graph ↥Λ E) (S : Finset ↥Λ) {X M U H : ℝ}
    (hx : 0 < X) (hm : 0 ≤ M) (hl : L.Fits P M) (hr : R.Fits Q M)
    (hu : 0 < U) (hh : 1 ≤ H)
    (he : ∀ h ∈ Set.Icc (0:ℝ) 1, ∀ k ∈ Set.Icc (0:ℝ) 1,
      ∀ x : ↥L.support, ∀ y : ↥R.support, ∀ i j : Fin 2,
        (reports l r Y X h k).moment g S i j ⟨x.val,l x.property⟩ ⟨y.val,r y.property⟩ 8 ≤ U^8) :
    Y.info (panel L X l) (panel R X r) g S ≤
      (M/X)^2 * 2 * ∑ x : ↥L.support, ∑ y : ↥R.support,
        (H*U*(misses g S ⟨x.val,l x.property⟩ ⟨y.val,r y.property⟩).toReal + U^2/H^6) := by
  let F (x : ↥L.support) (y : ↥R.support) :=
    H*U*(misses g S ⟨x.val,l x.property⟩ ⟨y.val,r y.property⟩).toReal + U^2/H^6
  let W := ∑ x : ↥L.support, ∑ y : ↥R.support, F x y
  change _ ≤ (M/X)^2 * 2 * W
  rw [show (M/X)^2 * 2 * W = (M/X)^2 * (4*W) / 2 by ring]
  refine Channel.info_le _ _ _ _ _ fun h hh' k hk => ?_
  unfold Channel.total
  refine le_trans (b := ∑ i : ↥L.support × Fin 2, ∑ j : ↥R.support × Fin 2,
    (M/X)^2 * F i.1 j.1) (sum_le_sum fun i _ => sum_le_sum fun j _ => ?_) ?_
  · have hw : ((panel L X l).amp i * (panel R X r).amp j)^2 ≤ (M/X)^2 := by
      rw [mul_pow,sq (M/X)]
      exact mul_le_mul (panel_sq L _ l hx hl i) (panel_sq R _ r hx hr j)
        (sq_nonneg _) (div_nonneg hm hx.le)
    have hp : 0 ≤ (reports l r Y X h k).moment g S i.2 j.2
        ⟨i.1.val,l i.1.property⟩ ⟨j.1.val,r j.1.property⟩ 2 :=
      integral_nonneg fun _ => integral_nonneg fun _ => sq_nonneg _
    exact mul_le_mul hw (second _ _ _ _ _ _ _ hu hh (he h hh' k hk i.1 j.1 i.2 j.2))
      hp (sq_nonneg _)
  simp only [Fintype.sum_prod_type,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,
    Nat.cast_ofNat,← mul_sum]
  unfold W
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Panel.White.Bridge.Cost
end
