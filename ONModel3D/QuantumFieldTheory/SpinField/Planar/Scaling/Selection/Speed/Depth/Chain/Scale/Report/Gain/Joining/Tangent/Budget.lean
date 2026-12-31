module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Tangent.Rate
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Choice of scales for the diagonal, the lower moment and the
clipping error, in that order. The second depth leaves enough
iterations to damp the lower moment. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response

open Filter
open scoped Topology

def cost (p n w : ℕ) (D κ X Y Z δ : ℝ) :=
  (κ^n)^p * (((2^w+1)^3:ℕ):ℝ)^p *
    ((2:ℝ)^p * D^n * X^p + (D^n)^(2*p) * (D^n)^2 * (2 * Y^p + 3*δ^2*Z^p))

variable {p n L T M w : ℕ} {D κ X Y Z δ q C : ℝ}

theorem cost_mono (hD : 0 ≤ D) (hk : 0 ≤ κ) (hy : 0 ≤ Y) (hz : 0 ≤ Z)
    {Y' Z' : ℝ} (hy' : Y ≤ Y') (hz' : Z ≤ Z') :
    cost p n w D κ X Y Z δ ≤ cost p n w D κ X Y' Z' δ := by
  unfold cost
  exact mul_le_mul_of_nonneg_left (add_le_add_right
    (mul_le_mul_of_nonneg_left (add_le_add
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy hy' _) (by norm_num))
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hz hz' _) (by positivity)))
      (by positivity)) _) (by positivity)

private def loss (p : ℕ) := ((2:ℝ)^3)^p

private def factor (p L : ℕ) (D : ℝ) := loss p * ((D^L)^(2*p) * (D^L)^2)

private theorem dyadic (p w : ℕ) :
    (((2^w+1)^3:ℕ):ℝ)^p ≤ loss p * loss p ^ w := by
  have h : (2:ℝ)^w + 1 ≤ 2 * 2^w := by
    linarith only [one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2) (n := w)]
  push_cast
  refine (pow_le_pow_left₀ (by positivity) (pow_le_pow_left₀ (by positivity) h 3) p).trans ?_
  rw [mul_pow,mul_pow,pow_right_comm (2:ℝ) w 3,pow_right_comm ((2:ℝ)^3) w p]
  exact le_rfl

private theorem split (hD : 0 ≤ D) (hk : 0 ≤ κ) (hk' : κ ≤ 1)
    (hX : 0 ≤ X) (hZ : 0 ≤ Z) (hq : 0 ≤ q) (hc : 0 ≤ C)
    (p L T M w : ℕ) :
    cost p (L*w) w D κ X (C * (q^T)^w * Z) (D^(L+T) * (D^(L+T))^w * Z)
        ((((2:ℝ)⁻¹)^M)^w) ≤
      loss p * 2^p * (loss p * (κ^p * D)^L)^w * X^p +
      (loss p * 2 * C^p * (factor p L D * (q^T)^p)^w * Z^p +
       loss p * 3 * (D^(L+T))^p * (factor p L D * (((2:ℝ)⁻¹)^M)^2)^w * ((D^(L+T))^p)^w * Z^p) := by
  unfold cost factor
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (dyadic p w)
    (by positivity)) (by positivity)).trans ?_
  rw [mul_add _ ((2:ℝ)^p * D^(L*w) * X^p)]
  apply add_le_add
  · rw [pow_right_comm κ (L*w) p,pow_mul (κ^p),pow_mul D L w,
      mul_pow (loss p),mul_pow (κ^p),mul_pow ((κ^p)^L)]
    exact le_of_eq (by ring)
  rw [mul_assoc ((κ^(L*w))^p)]
  refine (mul_le_of_le_one_left ?_ (pow_le_one₀ (pow_nonneg hk _) (pow_le_one₀ hk hk'))).trans ?_
  · unfold loss; positivity
  rw [pow_mul D L w,pow_right_comm (D^L) w (2*p),pow_right_comm (D^L) w 2,
    pow_right_comm (((2:ℝ)⁻¹)^M) w 2]
  simp only [mul_pow,pow_right_comm (q^T) w p,pow_right_comm (D^(L+T)) w p]
  exact le_of_eq (by ring)

theorem unit (hD : 1 ≤ D) (hs : D*κ^2 < 1) : κ ≤ 1 := by
  by_contra! h
  exact hs.not_ge (one_le_mul_of_one_le_of_one_le hD (one_le_pow₀ h.le))

set_option maxHeartbeats 1200000 in
theorem budget (hD : 1 ≤ D) (hk : 0 ≤ κ) (hs : D*κ^2 < 1) (hp : 2 ≤ p)
    (hq : 0 ≤ q) (hq' : q < 1) (hc : 0 ≤ C) :
    ∃ L : ℕ, 0 < L ∧ ∃ T M : ℕ, 0 < M ∧ ∃ ρ : ℝ, 0 < ρ ∧ ρ < 1 ∧
      ∀ᶠ w : ℕ in atTop, ∀ v < L+T, ∀ X Z : ℝ, 0 ≤ X → 0 ≤ Z →
      cost p (L*w) w D κ X (C * q^(T*w+v) * Z) (D^(T*w+v) * Z) ((((2:ℝ)⁻¹)^M)^w) ≤
        (ρ^(L*w+(T*w+v)))^p * (X^p + Z^p) / 2 := by
  have hD' := zero_lt_one.trans_le hD
  have hk' := unit hD hs
  have hsmall : κ^p * D < 1 := by
    rw [mul_comm]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hk hk' hp) hD'.le).trans_lt hs
  obtain ⟨L,hL,h₁⟩ := smaller (by positivity) hsmall (loss p)
  obtain ⟨T,_,h₂⟩ := smaller (pow_nonneg hq p) (pow_lt_one₀ hq hq' (by omega : p ≠ 0))
    (factor p L D)
  rw [pow_right_comm q p T] at h₂
  obtain ⟨M,hM,h₃⟩ := smaller (by norm_num : (0:ℝ) ≤ ((2:ℝ)⁻¹)^2)
    (by norm_num) (factor p L D * (D^(L+T))^p)
  rw [pow_right_comm (2:ℝ)⁻¹ 2 M,mul_right_comm] at h₃
  obtain ⟨ρ,hr,hr',hr₁,hr₂,hr₃⟩ := near h₁ h₂ h₃ ((L+T)*p)
  refine ⟨L,hL,T,M,hM,ρ,hr,hr',?_⟩
  filter_upwards [absorb (by unfold loss; positivity) hr₁ (loss p * 2^p),
    absorb (by unfold factor loss; positivity) hr₂ (loss p * 2 * C^p),
    absorb (by unfold factor loss; positivity) hr₃ (loss p * 3 * (D^(L+T))^p)]
    with w ha hb he
  intro v hv X Z hx hz
  have ht : T*w+v ≤ (L+T)*(w+1) := by rw [Nat.mul_succ,Nat.add_mul]; omega
  have hn : L*w+(T*w+v) ≤ (L+T)*(w+1) := by rw [Nat.mul_succ,Nat.add_mul]; omega
  have hqv : q^(T*w+v) ≤ (q^T)^w := by
    rw [← pow_mul]
    exact pow_le_pow_of_le_one hq hq'.le (by omega)
  have hdv : D^(T*w+v) ≤ D^(L+T) * (D^(L+T))^w := by
    rw [← pow_succ',← pow_mul]
    exact pow_le_pow_right₀ hD ht
  refine (cost_mono hD'.le hk (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hqv hc) hz)
    (mul_le_mul_of_nonneg_right hdv hz)).trans
    ((split hD'.le hk hk' hx hz hq hc p L T M w).trans ?_)
  have hu : (ρ^((L+T)*p))^(w+1) ≤ (ρ^(L*w+(T*w+v)))^p := by
    rw [← pow_mul,← pow_mul,Nat.mul_right_comm]
    exact pow_le_pow_of_le_one hr.le hr'.le (Nat.mul_le_mul_right p hn)
  rw [mul_pow _ ((D^(L+T))^p) w] at he
  have ha' := mul_le_mul_of_nonneg_right (ha.trans hu) (pow_nonneg hx p)
  have hb' := mul_le_mul_of_nonneg_right (hb.trans hu) (pow_nonneg hz p)
  have he' := mul_le_mul_of_nonneg_right (he.trans hu) (pow_nonneg hz p)
  linarith only [ha',hb',he',mul_nonneg (pow_nonneg (pow_nonneg hr.le (L*w+(T*w+v))) p)
    (pow_nonneg hx p)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Response
end
