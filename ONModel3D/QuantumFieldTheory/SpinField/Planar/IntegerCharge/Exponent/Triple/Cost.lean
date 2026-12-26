module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Kernel
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Shift
import ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Split.Upper

/-! The diameter of the inner box costs three dyadic steps. The same
shift on the far pair covers its allowed separation. Each split pair
therefore costs one ratio, and a coincident pair costs none. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple

open NonGaussian Scaling Scaling.Collision Split

variable {ν : State} {S : LatticeFamily} {z : UnitFn} {μ : FieldLaw 2} {Δ : ℝ}

private theorem pay {p q T V B H C : ℝ} (hp : 0 < p) (hT : 0 ≤ T) (hV : 0 ≤ V)
    (hB : 0 ≤ B) (hs : p ≤ B*q) (hC : B*H ≤ C) (h : q*T ≤ H*V) :
    T ≤ C * (V/p) := by
  rw [← mul_div_assoc, le_div_iff₀ hp, mul_comm T]
  calc
    _ ≤ B*q*T := mul_le_mul_of_nonneg_right hs hT
    _ ≤ B*H*V := by
      rw [mul_assoc, mul_assoc]
      exact mul_le_mul_of_nonneg_left h hB
    _ ≤ _ := mul_le_mul_of_nonneg_right hC hV

theorem costs (h : Magnetic ν S z μ Δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ i k j : ℕ, i+8 ≤ j → k+8 ≤ j →
      ∀ x t : Site, Remote j x → Remote j t → ‖x-t‖ ≤ (2 : ℝ)^(k+3) →
      ∀ q ∈ box (4*2^i), ∀ w ∈ box (4*2^i),
        let B := (amp ν j)^2 / rate ν i
        let L := B / rate ν k
        U ν x x q q ≤ C * B * rate ν i ∧ U ν x x q w ≤ C * B ∧
        U ν x t q q ≤ C * L * rate ν i ∧ U ν x t q w ≤ C * L := by
  obtain ⟨_,_,hk⟩ := Split.kernel h
  obtain ⟨H,hH,hu⟩ := Split.upper h
  obtain ⟨D,hD,hs⟩ := Split.shift h 3
  let C := max 1 (D*D*H)
  have hC : 1 ≤ C := le_max_left ..
  have hD' := zero_le_one.trans hD
  have hc : D*D*H ≤ C := le_max_right ..
  have hc' : D*H ≤ C :=
    (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hD' hD) hH.le).trans hc
  refine ⟨C,hC,?_⟩
  intro i k j hij hkj x t hx ht hxt q hq w hw
  have hxq := band hij hx hq
  have hxw := band hij hx hw
  have htq := band hij ht hq
  have htw := band hij ht hw
  have hqw : ‖q-w‖ ≤ (2 : ℝ)^(i+3) := by
    refine (norm_sub_le q w).trans ((add_le_add (Critical.mem_box_norm.mp hq)
      (Critical.mem_box_norm.mp hw)).trans_eq ?_)
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_two, Nat.cast_ofNat, pow_add]
    ring
  have hi := rate_pos h.free i
  have hl := rate_pos h.free k
  have hsi := (hs i).2.2.2.1
  have hsk := (hs k).2.2.2.1
  have hpair : rate ν i * rate ν k ≤ D*D * (rate ν (i+3) * rate ν (k+3)) := by
    rw [mul_mul_mul_comm D]
    exact mul_le_mul hsi hsk hl.le (hi.le.trans hsi)
  refine ⟨?_,?_,?_,?_⟩
  · rw [mul_assoc, div_mul_cancel₀ _ hi.ne']
    exact (hk j x q hxq).2.trans (le_mul_of_one_le_left (sq_nonneg _) hC)
  · exact pay hi (nonneg h.free ..) (sq_nonneg _) hD' hsi hc'
      ((hu (i+3) j (by omega) x x q w hxq hxw hxq hxw hqw).2.1 rfl)
  · rw [mul_assoc, div_right_comm, div_mul_cancel₀ _ hi.ne']
    rw [show U ν x t q q = U ν q q x t from Bridge.fourPoint_swap ..]
    exact pay hl (nonneg h.free ..) (sq_nonneg _) hD' hsk hc'
      ((hu (k+3) j (by omega) q q x t hxq.symm htq.symm hxq.symm htq.symm hxt).2.1 rfl)
  · rw [div_div]
    exact pay (mul_pos hi hl) (nonneg h.free ..) (sq_nonneg _) (mul_nonneg hD' hD') hpair hc
      ((hu (i+3) j (by omega) x t q w hxq hxw htq htw hqw).2.2 (k+3) (by omega) hxt)

theorem lower (h : Magnetic ν S z μ Δ) :
    ∃ c : ℝ, 0 < c ∧ ∀ {i j : ℕ} {x q : Site}, i+8 ≤ j → Remote j x →
      q ∈ box (4*2^i) → c * (amp ν j)^2 ≤ U ν x x q q := by
  obtain ⟨c,hc,hk⟩ := Split.kernel h
  exact ⟨c,hc,fun hij hx hq => (hk _ _ _ (band hij hx hq)).1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.IntegerCharge.Exponent.Triple
