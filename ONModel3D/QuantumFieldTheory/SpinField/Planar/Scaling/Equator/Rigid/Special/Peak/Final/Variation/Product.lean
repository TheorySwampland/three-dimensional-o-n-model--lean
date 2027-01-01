module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Variation.Jet
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Multiplication preserves the approximation order after one halving of the radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation

open Source.Expansion
open Real Filter Finset
open scoped Topology

variable {K B r t h E : ℝ} {n : ℕ} {f g : ℝ → ℝ}

theorem series_bound (hp : Series K f) (ht : |t| ≤ 1/2) : |f t| ≤ 2*K := by
  have he := remainder (f := f) one_pos hp.nonneg (by simpa using hp.choose_spec.1 :
    ∀ i, |hp.choose i * (1:ℝ)^i| ≤ K) (hp.choose_spec.2 t (by linarith only [ht])) ht 0
  simpa using he

theorem Jet.bound (u : Jet n K f) (ht : |t| ≤ 1/2) : |f t| ≤ 3*K := by
  obtain ⟨p,hp,hu⟩ := u
  have hi := (hu t ht).trans (mul_le_of_le_one_right hp.nonneg
    (pow_le_one₀ (abs_nonneg _) (by linarith only [ht])))
  have he := abs_add_le (f t - p t) (p t)
  rw [sub_add_cancel] at he
  linarith only [he,hi,series_bound hp ht]

theorem Jet.product (u : Jet n K f) (v : Jet n B g) :
    Jet n (5*K*B) (fun t => f (t/2)*g (t/2)) := by
  have hK := u.nonneg
  have hB := v.nonneg
  have hx {x : ℝ} (hx : |x| ≤ 1/2) := v.bound hx
  obtain ⟨p,hp,hu⟩ := u
  obtain ⟨q,hq,hv⟩ := v
  refine ⟨_,(hp.product hq).mono (by linarith only [mul_nonneg hK hB]),fun t ht => ?_⟩
  have hm : |t/2| ≤ |t| := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact div_le_self (abs_nonneg t) (by norm_num)
  have hl := hm.trans ht
  rw [show f (t/2) * g (t/2) - p (t/2)*q (t/2) =
    (f (t/2)-p (t/2))*g (t/2) + p (t/2)*(g (t/2)-q (t/2)) by ring]
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul]
  refine (add_le_add (mul_le_mul (hu _ hl) (hx hl) (abs_nonneg _) (by positivity))
    (mul_le_mul (series_bound hp hl) (hv _ hl) (abs_nonneg _) (by positivity))).trans ?_
  convert! mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hm n)
    (by positivity : 0 ≤ 5*K*B) using 1
  ring

theorem Jet.const (r : ℝ) : Jet n |r| (fun _ => r) := by
  refine of_series ⟨fun j => if j = 0 then r else 0,?_,fun t _ => ?_⟩
  · intro j
    dsimp only
    split
    · exact le_rfl
    simp
  refine (hasSum_ite_eq (0:ℕ) r).congr_fun fun j => ?_
  by_cases hj : j = 0 <;> simp [hj]

theorem Jet.times (u : Jet n K f) : Jet n K (fun t => t*f t) := by
  obtain ⟨p,hp,hu⟩ := u
  refine ⟨_,hp.times,fun t ht => ?_⟩
  rw [← mul_sub,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _) (by linarith only [ht])).trans (hu t ht)

theorem Jet.power (u : Jet n K f) (k : ℕ) : Jet n K (fun t => t^k*f t) := by
  induction k with
  | zero => simpa using u
  | succ k ih => exact ih.times.congr fun _ _ => by rw [pow_succ]; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Variation
end
