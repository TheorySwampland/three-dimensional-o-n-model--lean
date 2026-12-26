module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Setup
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Ginibre
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Translate
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Free
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Bound
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Floor.Power
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Step.Far

/-! Two parallel bridges have length 2^j. Only after fixing their
transverse separation do we send the length to infinity. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent

open NonGaussian Scaling Scaling.Collision Filter Threshold Qualification

variable {ν : State} {p K L : ℝ}

namespace Floor

private theorem distant (b : Site) (hb : 2*‖b‖ ≤ L) (a : Site) (ha : ‖a‖ = L) :
    L ≤ 2*‖a-b‖ ∧ L ≤ 2*‖a+b‖ := by
  have hm := norm_add_le (a-b) b
  rw [sub_add_cancel] at hm
  have hp := norm_sub_le (a+b) b
  rw [add_sub_cancel_right] at hp
  constructor <;> linarith only [hm,hp,hb,ha]

private theorem hit_sum (hν : IsFreeBoundaryState betaChi ν)
    (hK : 0 < K) {a b c d : Site} {A : ℝ} (hA : 0 < A)
    (hu : ∀ x, Bridge.fourPoint ν x x a b ≤ K * A * cloud p a b x)
    (hv : ∀ x, Bridge.fourPoint ν x x c d ≤ K * A * cloud p c d x)
    {Λ : Finset Site} (hs : ∑ x ∈ Λ, cloud p a b x * cloud p c d x ≤ 1 / (2*K^2)) :
    ∑ x ∈ Λ, Bridge.fourPoint ν x x a b * Bridge.fourPoint ν x x c d ≤ A^2/2 := by
  have hn (x : Site) : 0 ≤ Bridge.fourPoint ν x x c d := by
    rw [StatisticalMechanics.free_unique hν free_at_chi]
    exact Bridge.fourPoint_nonneg betaChi_pos.le ..
  calc
    _ ≤ ∑ x ∈ Λ, (K*A)^2 * (cloud p a b x * cloud p c d x) := by
      apply Finset.sum_le_sum
      intro x _
      exact (mul_le_mul (hu x) (hv x) (hn x)
        (mul_nonneg (mul_pos hK hA).le (cloud_pos ..).le)).trans_eq (by ring)
    _ ≤ (K*A)^2 * (1 / (2*K^2)) := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hs (sq_nonneg _)
    _ = _ := by field_simp

end Floor

open Floor

/-- A power strictly better than 3/2 cannot bound all late axial amplitudes.
The estimate uses only the two finite bridges, in the same free volume. -/
theorem Magnetic.chargeFloor {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}
    (h : Magnetic ν S z μ Δ) : ChargeFloor ν := by
  by_contra hn
  obtain ⟨p,C,hp,hC,hb⟩ := Floor.power h hn
  obtain ⟨K,hK,ha⟩ := both h hp hC hb
  obtain ⟨L,_,hs⟩ := apart hp (show 0 < 1 / (2*K^2) by positivity)
  obtain ⟨l,hl⟩ := exists_nat_ge L
  let u : Site := Pi.single 1 (l:ℤ)
  have hu : L ≤ ‖u‖ := by simpa [u,Pi.norm_single] using hl
  have hg := twoPoint_pos h.free u
  obtain ⟨j,hj,hv⟩ := ((tendsto_pow_atTop_atTop_of_one_lt one_lt_two
    |>.eventually (eventually_ge_atTop (2*‖u‖))).and
      ((vanish hp hK h).eventually_lt_const (half_pos hg))).exists
  let v := site j
  have he : ‖v‖ = (2:ℝ)^j := by simpa [v, site] using Step.axis_norm (2^j)
  obtain ⟨hm,hsu⟩ := distant u hj v he
  have h1 : L ≤ ‖(0:Site)-u‖ := by simpa using hu
  have h2 : L ≤ ‖(0:Site)-(v+u)‖ := by
    rw [zero_sub,norm_neg]
    linarith only [hu,hj,hsu]
  have h3 : L ≤ ‖v-u‖ := by linarith only [hu,hj,hm]
  have h4 : L ≤ ‖v-(v+u)‖ := by simpa using hu
  have hA := Threshold.axial_pos h.free (2^j)
  have h₀ : (2:ℝ)^j ≤ ‖(0:Site)-v‖ := by simp [he]
  have h₁ : (2:ℝ)^j ≤ ‖u-(v+u)‖ := by simpa using h₀
  have hlower := Floor.free h.free 0 v u (v+u) (U := (axial ν (2^j))^2/2) fun Λ =>
    hit_sum h.free hK hA (fun x => (ha j 0 v x).1 h₀)
      (fun x => (ha j u (v+u) x).1 h₁) (hs 0 v u (v+u) h1 h2 h3 h4 Λ)
  rw [sub_zero,add_sub_cancel_right] at hlower
  change axial ν (2^j) * axial ν (2^j) ≤ _ at hlower
  have hupper := combine h.free 0 v u (v+u)
  rw [sub_zero] at hupper
  have hh : (2:ℝ)^j ≤ 2 * ‖v‖ := by rw [he]; linarith only [show 0 ≤ (2:ℝ)^j by positivity]
  have ha₀ := (ha j v (v+u) 0).2 (by simpa using hh) (by simpa using hsu)
  have ha₁ := (ha j v (v+u) u).2 hm (by simpa using hh)
  have hu' := mul_lt_mul_of_pos_right ((div_lt_iff₀ hA).mp hv) hA
  linarith only [hu',ha₀,ha₁,hupper,mul_le_mul_of_nonneg_left hlower hg.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent
