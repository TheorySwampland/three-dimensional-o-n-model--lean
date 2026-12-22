module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Exit
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Marked.Penalty

/-! An exit carries a time mark only on the lost word. On confined words the normalized partition comparison preserves the whole terminal reading. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain

open MeasureTheory
open scoped ENNReal
open Sector
variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : Graph I E) {q r : I → ℝ} {a b x : I} {p n : I → ℕ} {S : Finset I}

open scoped Classical
variable {P : List I → Prop} {D Y : Finset I} {m t e : ℝ}

theorem read_const (q : I → ℝ) (a b : I) (u : List I) (r : ℝ≥0∞) :
    Marked.read g q a b (fun _ => r) u = r * ordinary g q a b u := by
  apply (ENNReal.mul_right_inj (Z_pos g q).ne' (Z_top g q)).mp
  rw [← bare_word g (F := fun _ => r) measurable_const,mul_left_comm (Z g q),
    ← bare_vacuum]
  have he : Z g * (fun _ => r) = fun q => r * Z g q := funext fun _ => mul_comm ..
  rw [he,integrate_smul _ (measurable_Z _),mul_left_comm]

theorem cutoff_value (x : ℝ) (ht : 0 < t) (k : ℕ) :
    ENNReal.ofReal x ≤ ENNReal.ofReal t +
      ENNReal.ofReal (1/t^k) * ENNReal.ofReal (x^(k+1)) := by
  rcases le_total x 0 with hh|hh
  · rw [ENNReal.ofReal_of_nonpos hh]
    exact zero_le
  rw [← ENNReal.ofReal_mul (by positivity),← ENNReal.ofReal_add ht.le (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  simpa only [mul_one] using tail hh zero_le_one (le_refl (1:ℝ)) ht k

theorem mark_exit (hq : 0 ≤ q) (hQ : q ≤ 1) (a b : I)
    (hc : ∀ x ∈ Y, q x = 1) (m : ℝ) (ht : 0 < t) (k : ℕ)
    (hp : ∀ u, P u → ∀ i ∈ u, q i = 1) (u : List I) :
    Marked.read g 1 a b (fun r => ENNReal.ofReal (Marked.unitTime Y m r)) u ≤
      Marked.read g q a b (fun r => ENNReal.ofReal (Marked.unitTime Y m r)) u +
      (ENNReal.ofReal t * (if ¬P u then ordinary g 1 a b u else 0) +
        ENNReal.ofReal (1/t^k) *
          Marked.read g 1 a b (fun r => ENNReal.ofReal (Marked.unitTime Y m r ^ (k+1))) u) := by
  have hm := Marked.measurable_unitTime Y m
  by_cases hh : P u
  · refine le_trans (Prediction.read_mono g hq hQ (hp u hh) hm.ennreal_ofReal ?_) le_self_add
    intro r _ _
    have he : Marked.stay Y (q*r) = Marked.stay Y r := by
      exact Finset.sum_congr rfl fun i hi => by rw [Pi.mul_apply,hc _ hi,one_mul]
    rw [Marked.unitTime,Marked.unitTime,he]
  rw [ite_eq_left hh]
  have he := Marked.pay_read g 1 a b (R := {0}) (r := fun _ => ENNReal.ofReal (1/t^k))
    (f := fun _ r => ENNReal.ofReal (Marked.unitTime Y m r ^ (k+1)))
    hm.ennreal_ofReal (F := fun _ => ENNReal.ofReal t) measurable_const
    (fun _ _ => (hm.pow_const _).ennreal_ofReal)
    (fun r => by rw [Finset.sum_singleton]; exact cutoff_value _ ht k) u
  rw [Finset.sum_singleton,read_const] at he
  exact he.trans le_add_self

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain
end
