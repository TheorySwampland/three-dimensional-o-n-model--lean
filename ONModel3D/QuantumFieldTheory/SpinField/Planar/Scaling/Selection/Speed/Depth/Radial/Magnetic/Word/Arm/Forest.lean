module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm.Segment
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Sum branch errors with the true multiplicative cost of each
forest. An additive error of the size of the whole reserve suffices,
even at a vertex with arbitrarily many children. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm

open Network.Diagram Network.Diagram.Forest
open Finset

variable {s : Shape} {A B θ η : ℝ} {x : Data s}
    {v w : Branch s → ℝ} {T C r D z : ℝ}

def bill (A B : ℝ) (x : Data s) (T C r : ℝ) (v : Branch s → ℝ) (i : Branch s) :=
  let K := children A B x univ (some i)
  T * r ^ Forest.length i * C ^ K.card * ∏ j ∈ K, v j

def total (A B : ℝ) (x : Data s) (T C : ℝ) (v : Branch s → ℝ) :=
  T * C ^ (roots A B x univ).card * ∏ i ∈ roots A B x univ, v i

theorem bill_nonneg (hT : 0 ≤ T) (hC : 0 ≤ C) (hr : 0 ≤ r)
    (hv : ∀ i, 0 ≤ v i) (A B : ℝ) (x : Data s) (i : Branch s) :
    0 ≤ bill A B x T C r v i :=
  mul_nonneg (mul_nonneg (mul_nonneg hT (pow_nonneg hr _)) (pow_nonneg hC _))
    (prod_nonneg fun j _ => hv j)

theorem pay (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hr : θ*D ≤ r)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (i : Branch s) :
    weight A B x θ i * bill A B x T C D w i ≤
      bill A B x T C r (charge A B x θ v w) i := by
  let K := children A B x univ (some i)
  let m := Forest.length i
  let u := charge A B x θ v w
  calc
    _ = T * D^m * C^K.card * (weight A B x θ i * ∏ j ∈ K, w j) := by
      rw [bill,mul_left_comm]
    _ ≤ T * D^m * C^K.card * (θ^m * ∏ j ∈ K, u j) :=
      mul_le_mul_of_nonneg_left (charge_at h hA hB hθ hw v i) (by positivity)
    _ = T * (θ*D)^m * C^K.card * ∏ j ∈ K, u j := by rw [mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (mul_nonneg hθ hD) hr m) hT)
      (pow_nonneg hC _)) (prod_nonneg fun j _ => charge_nonneg hv A B x θ w j)

theorem branch (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hT : 0 ≤ T) (hC : 0 ≤ C) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hr : θ*D ≤ r) (hη : η ≤ θ^marks s)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i) (i : Branch s)
    (h₁ : v i ≤ bill A B x T C r v i + η * bill A B x T C D w i)
    (h₂ : w i ≤ bill A B x T C D w i) :
    charge A B x θ v w i ≤ bill A B x (T+T) C r (charge A B x θ v w) i := by
  have hs := pay h hA hB hT hC hD hθ hr hv hw i
  have hn : 0 ≤ r := (mul_nonneg hθ hD).trans hr
  have hu : bill A B x T C r v i ≤ bill A B x T C r (charge A B x θ v w) i :=
    mul_le_mul_of_nonneg_left (charge_weak hv A B x θ w _)
      (mul_nonneg (mul_nonneg hT (pow_nonneg hn _)) (pow_nonneg hC _))
  have he := mul_le_mul_of_nonneg_right (hη.trans (weight_ge hθ hθ' A B x i))
    (bill_nonneg hT hC hD hw A B x i)
  have hf : weight A B x θ i * w i ≤ weight A B x θ i * bill A B x T C D w i :=
    mul_le_mul_of_nonneg_left h₂ (pow_nonneg hθ _)
  suffices H : bill A B x (T+T) C r (charge A B x θ v w) i =
      bill A B x T C r (charge A B x θ v w) i + bill A B x T C r (charge A B x θ v w) i by
    rw [H]
    exact max_le (h₁.trans (add_le_add hu (he.trans hs)))
      ((hf.trans hs).trans (le_add_of_nonneg_left ((bill_nonneg hT hC hn hv A B x i).trans hu)))
  simp only [bill,add_mul]

theorem forest (h : Valid A B x) (hA : 1 < A) (hB : A^2 < B)
    (hT : 1 ≤ T) (hC : 1 ≤ C) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hr : θ*D ≤ r) (hη : η ≤ θ^marks s)
    (hv : ∀ i, 0 ≤ v i) (hw : ∀ i, 0 ≤ w i)
    (h₁ : ∀ i, v i ≤ bill A B x T C r v i + η * bill A B x T C D w i)
    (h₂ : ∀ i, w i ≤ bill A B x T C D w i)
    (hz : z ≤ total A B x T C v + η * total A B x T C w) :
    z ≤ (T+T) * ((C * (T+T)) ^ endpoints s * r ^ marks s) := by
  have ht := zero_le_one.trans hT
  have hc := zero_le_one.trans hC
  have ht' := hT.trans (le_add_of_nonneg_right ht)
  let u := charge A B x θ v w
  let K := roots A B x univ
  have hb := cost_bound h hA hB ht' hC ((mul_nonneg hθ hD).trans hr)
    u (charge_nonneg hv A B x θ w) fun i =>
      branch h hA hB ht hc hD hθ hθ' hr hη hv hw i (h₁ i) (h₂ i)
  have hu : total A B x T C v ≤ total A B x T C u :=
    mul_le_mul_of_nonneg_left (charge_weak hv A B x θ w K) (by positivity)
  have hf := charge_strong hθ hw A B x v (roots A B x univ)
  rw [weight_top h hA hB] at hf
  have hs : η * total A B x T C w ≤ total A B x T C u := by
    rw [total,mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_right hη
      (prod_nonneg fun i _ => hw i)).trans hf) (by positivity)
  have he := hz.trans (add_le_add hu hs)
  simp only [total,mul_assoc,← add_mul] at he
  exact he.trans (mul_le_mul_of_nonneg_left hb (zero_le_one.trans ht'))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Arm
end
