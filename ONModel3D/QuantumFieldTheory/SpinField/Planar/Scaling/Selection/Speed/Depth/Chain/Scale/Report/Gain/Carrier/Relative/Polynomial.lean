module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative.Compare
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Variation.Cost
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The extra powers of the radius are fixed once the incoming
distance and the requested moment have been selected. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative

open Meet.Taylor (loss loss_nonneg)
open Real (log exp)

private theorem scale {x δ E : ℝ} (hx : 1 ≤ x) (hδ : 0 ≤ δ) (hδ' : δ ≤ 1)
    (hE : 0 ≤ E) {J a b r s : ℕ} {u C : ℝ} (hC : 0 ≤ C) (hu : u ≤ C*x^s)
    (hr : J ≤ r) (hb : s+a*r ≤ b) :
    u * (x^a*δ)^r ≤ C * (x^b * (δ^J + E)) := by
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hsmall := pow_le_pow_of_le_one hδ hδ' hr
  calc
    _ ≤ C*x^s * (x^a*δ)^r := mul_le_mul_of_nonneg_right hu (by positivity)
    _ = C * (x^(s+a*r) * δ^r) := by rw [pow_add,pow_mul,mul_pow]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul
      (pow_le_pow_right₀ hx hb) (hsmall.trans (le_add_of_nonneg_right hE))
      (by positivity) (by positivity)) hC

theorem root_bound {x B : ℝ} (hx : 1 ≤ x) (hB : 0 ≤ B) (b : ℕ) :
    Real.sqrt (B*x^b) ≤ (B+1)*x^b := by
  have hx' : 1 ≤ x^b := one_le_pow₀ hx
  have hp : 0 ≤ (B+1)*x^b := mul_nonneg (by positivity) (zero_le_one.trans hx')
  refine Real.sqrt_le_iff.mpr ⟨hp,?_⟩
  have hm : B*x^b ≤ (B+1)*x^b :=
    mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (zero_le_one.trans hx')
  rw [sq]
  exact hm.trans (le_mul_of_one_le_right hp
    (one_le_mul_of_one_le_of_one_le (by linarith) hx'))

theorem cost_bound {D B M : ℝ} (hD : 0 < D) (hB : 0 < B) (hM : 0 < M)
    (κ c : ℝ) (k J a b : ℕ) :
    ∃ C > (0:ℝ), ∃ e : ℕ, ∀ (n : ℕ) {δ : ℝ}, 0 ≤ δ → δ ≤ 1 →
      cost κ D (B*(1+(n:ℝ))^b) (M*exp (-(c*n))) δ k J a n ≤
        C * (1+(n:ℝ))^e * (δ^J + exp (-(c*n))) := by
  let L := 2+8*|log κ|
  let A := L^k*(2*3^(2*J))
  let F := 8^k*((4*3^J)*D^k)
  let G := (4*3^J)*(B+1)
  let C := 5^(k-1) * (A + (2*M + (F + (G+M))))
  have hL : 0 < L := by unfold L; positivity
  have hA : 0 < A := by unfold A; positivity
  have hF : 0 < F := by unfold F; positivity
  have hG : 0 < G := by unfold G; positivity
  let e := 4*k+b+a*(2*J)
  refine ⟨C,by unfold C; positivity,e,?_⟩
  intro n δ hδ hδ'
  let x := 1+(n:ℝ)
  let E := exp (-(c*n))
  let U := x^e * (δ^J+E)
  let R := x^a * δ
  have hx : 1 ≤ x := le_add_of_nonneg_right (Nat.cast_nonneg _)
  have hx' := zero_le_one.trans hx
  have hE : 0 ≤ E := Real.exp_nonneg _
  have h₀ : M*E ≤ M*U :=
    mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (pow_nonneg hδ _)).trans
      (le_mul_of_one_le_left (add_nonneg (pow_nonneg hδ _) hE) (one_le_pow₀ hx))) hM.le
  have h₁ : loss κ (box n)^k * (2*3^(2*J)*R^(2*J)) ≤ A*U := by
    rw [← mul_assoc]
    refine scale hx hδ hδ' hE (s := 3*k) hA.le ?_ (by omega) (by unfold e; omega)
    refine (mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (loss_nonneg ..) (Variation.loss_bound κ n) k) (by positivity)).trans_eq ?_
    change (L*x^3)^k*(2*3^(2*J)) = _
    rw [mul_pow,← pow_mul]
    unfold A
    ring
  have h₂ : (8*x^4)^k * ((4*3^J)*D^k*R^J) ≤ F*U := by
    rw [← mul_assoc]
    refine scale hx hδ hδ' hE (s := 4*k) hF.le (le_of_eq ?_) le_rfl ?_
    · rw [mul_pow,← pow_mul]
      unfold F
      ring
    · have hz := Nat.mul_le_mul_left a (show J ≤ 2*J by omega)
      unfold e
      omega
  have h₃ : (4*3^J)*Real.sqrt (B*x^b)*R^J ≤ G*U := by
    refine scale hx hδ hδ' hE (s := b) hG.le ?_ le_rfl ?_
    · exact (mul_le_mul_of_nonneg_left (root_bound hx hB.le b) (by positivity)).trans_eq
        (mul_assoc _ _ _).symm
    · have hz := Nat.mul_le_mul_left a (show J ≤ 2*J by omega)
      unfold e
      omega
  calc
    _ ≤ 5^(k-1) * (A*U + (2*(M*U) + (F*U + (G*U + M*U)))) :=
      mul_le_mul_of_nonneg_left (add_le_add h₁
        (add_le_add (mul_le_mul_of_nonneg_left h₀ zero_le_two)
          (add_le_add h₂ (add_le_add h₃ h₀)))) (by positivity)
    _ = C*x^e*(δ^J+E) := by unfold C U; ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Relative
