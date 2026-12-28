module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact.Hit

/-! Mass of the changed pairs. After canceling the time units, the
only remaining scale factor is the outer-to-inner ratio of the
two actual charge weights. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact

open NonGaussian Qualification Axis
open IntegerCharge.Growth.History (State)
open scoped Classical

variable {ν : State} {V : Annulus} {N i j s δ : ℕ} {R U K ε : ℝ}

theorem stack_lower (hν : IsFreeBoundaryState betaChi ν) (hK : 0 ≤ K)
    (hr : ∀ z, Replay ν V K N i j z R) (ht : (2:ℝ)^i ≤ V.a * 2^j)
    (hj : i ≤ j) (hd : 2^i ≤ δ) (hs : 2 * 2^i ≤ s) :
    ((box (2^i)).card : ℝ) * clock ν i ^ 2 *
      cost ν j (isolated V j s δ (N := N)) ≤ K^2 * stack ν V N j (2^i) s δ R := by
  let W := ordinary ν N j
  let F (u v : Leg N) := isolated V j s δ u v = 1
  let G (z : Site) := Detected V j (2^i) s δ R z (N := N)
  have he : (↑(box (2^i)).card : ℝ) * W.joint W F ≤ ∑ z ∈ centers V j, W.joint W (G z) :=
    Table.multiple W W fun _ _ h => centers_many h (by simpa using ht)
      (Nat.pow_le_pow_right (by decide) hj) hd hs R
  rw [← ordinary_cost hν (isolated_one V j s δ),mul_comm ((box (2^i)).card : ℝ),mul_assoc]
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans ?_
  rw [Finset.mul_sum,stack,Finset.mul_sum]
  exact Finset.sum_le_sum fun z _ => replay_twice hν hK (hr z) s δ

@[expose] noncomputable def constant (V : Annulus) (U K : ℝ) :=
  (K*21^3)^2 * coefficient V U

theorem coefficient_pos (V : Annulus) (hU : 0 ≤ U) : 0 < coefficient V U := by
  unfold coefficient
  positivity

theorem constant_pos (V : Annulus) (hU : 0 ≤ U) (hK : 0 < K) :
    0 < constant V U K := mul_pos (by positivity) (coefficient_pos V hU)

theorem clock_sq (hν : IsFreeBoundaryState betaChi ν) (i : ℕ) :
    clock ν i ^ 2 = ((2:ℝ)^i)^3 * volumeWeight ν i := by
  rw [clock,weight_eq hν]
  ring

theorem cancel (hν : IsFreeBoundaryState betaChi ν) (hU : 0 ≤ U) (he : 0 ≤ ε)
    {D : ℝ} (hD : 0 ≤ D)
    (h : ((box (2^i)).card : ℝ) * clock ν i ^ 2 * D ≤
      K^2 * (((box (10*2^i)).card : ℝ)^2 * (coefficient V U * ε * volumeWeight ν j))) :
    D * volumeWeight ν i ≤ constant V U K * ε * volumeWeight ν j := by
  have ha : ((2:ℝ)^i)^3 ≤ (box (2^i)).card := by exact_mod_cast cube_lower (2^i)
  have hb : ((box (10*2^i)).card : ℝ) ≤ 21^3 * ((2:ℝ)^i)^3 := by
    have hc := cube_upper 10 (t := 2^i) (one_le_pow₀ one_le_two)
    norm_num at hc ⊢
    exact hc
  have hf := coefficient_pos V hU
  have hp := Axis.weight_pos hν j
  have h₁ := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right ha (sq_nonneg (clock ν i))) hD
  have h₂ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (Nat.cast_nonneg _) hb 2)
    (by positivity : 0 ≤ coefficient V U * ε * volumeWeight ν j)) (sq_nonneg K)
  have h₃ := h₁.trans (h.trans h₂)
  rw [clock_sq hν] at h₃
  apply le_of_mul_le_mul_left _ (by positivity : 0 < (((2:ℝ)^i)^3)^2)
  unfold constant
  convert h₃ using 1 <;> ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Record.Contact
