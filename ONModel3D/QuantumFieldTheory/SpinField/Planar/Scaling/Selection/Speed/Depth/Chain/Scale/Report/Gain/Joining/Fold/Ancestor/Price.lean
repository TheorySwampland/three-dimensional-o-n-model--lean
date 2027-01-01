module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Ancestor.Moment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.WordJet.Shield.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass from individual moment bounds to the whole finite support. The price is polynomial in the number of local terms. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open scoped Classical

variable {Ω Y Z : Type} [Fintype Ω] {q : Ω → ℝ} {b : Ω → Y} {c : Ω → Z}
    {W V f g : Ω → Direction}

variable {I : Type} {T : Finset I} {a : I → Ω → ℝ} {d : Ω → ℝ} {M : ℝ}

theorem power_sum {t : I → ℝ} (h : T.Nonempty) (ht : ∀ i ∈ T, 0 ≤ t i) (p : ℕ) :
    (1 + ∑ i ∈ T, t i)^p ≤
      (1 + (T.card:ℝ))^p * ∑ i ∈ T, (1 + t i)^p := by
  obtain ⟨i,hi,hm⟩ := exists_max_image T t h
  have h₁ : (∑ j ∈ T, t j) ≤ (T.card:ℝ) * t i := by
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul T t (t i) hm
  have h₂ : 1 + ∑ j ∈ T, t j ≤ (1 + (T.card:ℝ)) * (1 + t i) := by
    linarith only [h₁,ht i hi,Nat.cast_nonneg (α := ℝ) T.card]
  refine (pow_le_pow_left₀ (add_nonneg zero_le_one (sum_nonneg ht)) h₂ p).trans ?_
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_left
    (single_le_sum (f := fun j => (1+t j)^p)
      (fun j hj => pow_nonneg (add_nonneg zero_le_one (ht j hj)) _) hi) (by positivity)

def totalFee (n p : ℕ) (M : ℝ) := (1 + (n:ℝ))^p * (n*M)

theorem sum_price (hq : ∀ x, 0 < q x) (h : T.Nonempty) (p : ℕ)
    (ha : ∀ i ∈ T, ∀ x, 0 ≤ a i x) (hd : ∀ x, 0 ≤ d x)
    (ht : ∀ x, d x ≤ ∑ i ∈ T, a i x)
    (hm : ∀ i ∈ T, ∑ x, q x * (1 + a i x)^p ≤ M) :
    ∑ x, q x * (1 + d x)^p ≤ totalFee T.card p M := by
  calc
    _ ≤ (1 + (T.card:ℝ))^p * ∑ x, q x * ∑ i ∈ T, (1 + a i x)^p := by
      rw [mul_sum]
      refine sum_le_sum fun x _ => ?_
      rw [mul_left_comm ((1 + (T.card:ℝ))^p)]
      refine mul_le_mul_of_nonneg_left ?_ (hq x).le
      exact (pow_le_pow_left₀ (add_nonneg zero_le_one (hd x))
        (add_le_add le_rfl (ht x)) p).trans
          (power_sum (t := fun i => a i x) h (fun i hi => ha i hi x) p)
    _ ≤ _ := by
      unfold totalFee
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      simp only [mul_sum]
      rw [sum_comm]
      simpa only [nsmul_eq_mul] using sum_le_card_nsmul T _ M hm

theorem power_series_price (hq : ∀ x, 0 < q x) (V : Ω → Direction) (k p : ℕ)
    (hm : ∀ i ≤ k, ∑ x, q x * (1 + |coeff i (V x)|)^p ≤ M) :
    ∑ x, q x * testNorm k 1 (V x)^p ≤ totalFee (k+1) p M := by
  have ha := sum_price (a := fun i x => |coeff i (V x)|) (d := fun x => testNorm k 1 (V x))
    hq (show (range (k+1)).Nonempty from ⟨0,mem_range.mpr (Nat.succ_pos k)⟩) p (fun _ _ _ => abs_nonneg _)
    (fun _ => apply_nonneg ..)
    (fun x => by simp only [testNorm,radius_eq,realNorm_eq,abs_one,one_pow,mul_one,le_rfl])
    (fun i hi => hm i (mem_range_succ_iff.mp hi))
  rw [card_range] at ha
  refine le_trans ?_ ha
  exact sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (apply_nonneg _ _) (le_add_of_nonneg_left zero_le_one) p) (hq x).le

def densityFee (n k p : ℕ) (M : ℝ) := ((k:ℝ)+2)^p * totalFee n (k*p) M

theorem density_price (hq : ∀ x, 0 < q x) (h : T.Nonempty) (P : I → Ω → Direction)
    (k p : ℕ) (h₀ : ∀ i ∈ T, ∀ x, constantCoeff (P i x) = 0)
    (hm : ∀ i ∈ T, ∑ x, q x * (1+testNorm k 1 (P i x))^(k*p) ≤ M) :
    ∑ x, q x * (1+testNorm k 1 (Shield.density T P x))^p ≤ densityFee T.card k p M := by
  let v := fun x => ∑ i ∈ T, P i x
  have ha := sum_price (a := fun i x => testNorm k 1 (P i x))
    (d := fun x => testNorm k 1 (v x)) hq h (k*p)
    (fun _ _ _ => apply_nonneg ..) (fun _ => apply_nonneg ..)
    (fun _ => map_sum_le_sum _ _ _) hm
  unfold densityFee
  refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (by positivity))
  rw [mul_sum]
  refine sum_le_sum fun x _ => ?_
  have hz : constantCoeff (v x) = 0 := by
    unfold v
    rw [map_sum]
    exact sum_eq_zero fun i hi => h₀ i hi x
  rw [mul_left_comm (((k:ℝ)+2)^p),pow_mul,← mul_pow]
  refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀
    (add_nonneg zero_le_one (apply_nonneg ..)) ?_ p) (hq x).le
  have ht : 1 ≤ (1+testNorm k 1 (v x))^k :=
    one_le_pow₀ (le_add_of_nonneg_right (apply_nonneg ..))
  change 1 + testNorm k 1 (Shield.tilt (v x)) ≤ _
  linarith only [ht,Shield.tilt_cost hz k]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor
end
