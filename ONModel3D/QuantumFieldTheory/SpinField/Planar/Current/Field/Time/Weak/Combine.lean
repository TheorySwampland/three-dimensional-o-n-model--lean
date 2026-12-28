module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Scale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Cover
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak.Input
import Mathlib.Tactic.Positivity

/-! Compare the retained time on the entire band with the original
sampling mean. A site need only survive half the local windows. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak

open StatisticalMechanics
open PhaseDiagram.Threshold (Side Cube)
open Critical (mem_box_norm slidingConstant)
open Scaling.Thermal.Length
open NonGaussian.Bridge (response_nonneg)
open Twist.Row
open Twist.Row.Jump (tile)
open scoped ENNReal

variable {s t : ℕ} {e H f A D : ℝ}

theorem centered {P : Side} {o : Cube P} {z : Site} {L : ℕ}
    (hp : 2*(4*s) < P.val) (hs : 7*t ≤ s) (hL : L*t ≤ s) (hz : z ∈ centers s t) :
    ball (L*t) (Region.place o z) ⊆ ball (4*s) o := by
  intro i hi
  have hz' := centers_subset hs hz
  have hi' := (Region.shifted_ball (by omega : 2*(3*s+L*t) < P.val) hz').mp hi
  rw [Region.mem_iff,mem_box_norm]
  exact (norm_le_norm_sub_add (Region.position o i) z).trans
    ((add_le_add (mem_box_norm.mp hi') (mem_box_norm.mp hz')).trans
      (by exact_mod_cast (show L*t+3*s ≤ 4*s by omega)))

theorem combine {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (G : NonGaussian.Bridge.Graph I E) (q : I → ℝ)
    (W : NonGaussian.Bridge.Graph (Option I) (E ⊕ I)) {Q : Option I → ℝ}
    (hQ : 0 ≤ Q) (hQ' : Q ≤ 1) (p : Site → I) (y : I)
    (ht : 1 ≤ t) (hs : 7*t ≤ s) (he : 0 < e) (hH : 0 ≤ H) (hf : 0 ≤ f) (hA : 0 ≤ A)
    (hD₁ : 686*A ≤ D) (hD₂ : 686*8*(H+343)/(e/2)*slidingConstant ≤ D) (B : ℕ) :
    let K := (s:ℝ)/t
    (∀ z ∈ centers s t, ∃ E ⊆ tile t z, (E.card:ℝ) ≤ A*(t:ℝ)^3/K^B ∧
      (∑ i ∈ tile t z \ E, point W Q (some y) none (some (p i))) ≤
        8*(H+343)*K^B*f*unit t/(e/2*density t) * Jump.mean G q p (tile t z) y) →
    ∃ E ⊆ region s t, (E.card:ℝ) ≤ D*(s:ℝ)^3/K^B ∧
      window W Q (some y) none (some ∘ p) (region s t \ E) ≤
        ENNReal.ofReal (D*K^(B+2)*f*Jump.mean G q p (box (3*s)) y / density s * unit t) := by
  intro K h
  have hts : t ≤ s := by omega
  have hk : 0 < K := div_pos (Nat.cast_pos.mpr (ht.trans hts)) (Nat.cast_pos.mpr ht)
  choose! U hU hn hl using h
  refine ⟨excluded s t U,excluded_subset ..,
    (removed_count ht hs hU hA (pow_pos hk B) hn).trans
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hD₁ (by positivity))
        (pow_nonneg hk.le B)),?_⟩
  rw [window_eq W _ _ hQ hQ']
  have hu := unit_pos ht
  have hd := density_pos ht
  have hd' := density_pos (ht.trans hts)
  have hm : 0 ≤ Jump.mean G q p (box (3*s)) y :=
    div_nonneg (Finset.sum_nonneg fun _ _ => response_nonneg ..) (Nat.cast_nonneg _)
  have h₁ := remainder ht hs (E := U) (T := fun i => point W Q (some y) none (some (p i)))
    (G := fun i => NonGaussian.Bridge.response G q y (p i))
    (fun _ => point_nonneg ..) (fun _ => response_nonneg ..)
    (show 0 ≤ 8*(H+343)*K^B*f*unit t/(e/2*density t) by positivity) hl
  refine ENNReal.ofReal_le_ofReal (h₁.trans ((scale_price ht hts he hH hf hm B).trans ?_))
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD₂ (pow_nonneg hk.le _)) hf) hm) hd'.le) hu.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Weak
