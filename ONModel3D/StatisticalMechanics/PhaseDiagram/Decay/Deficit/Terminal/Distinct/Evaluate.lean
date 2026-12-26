module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct.Newton
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-! Lattice evaluation at a marked endpoint by square-node extrapolation, slow/translate.md (4). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct

open Finset fwdDiff Table.Smooth

variable {D q r Q : ℕ}

/-- Extrapolate on a family of disjoint rescalings for each fixed node index.
Only a polynomial loss in the interpolation order is needed. -/
theorem nodes (hr : 1 ≤ r) (hq : 0 < q) (f : ℕ → ℝ) :
    f 0 ^ 2 ≤ 4*(r:ℝ)*∑ i ∈ range r, approx r f (q*(i+1)^2)^2 := by
  obtain ⟨p,hp,he⟩ := polynomial hr f
  have e₀ : p.eval 0 = f 0 := by
    obtain ⟨n,h⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
    simpa only [h,Nat.cast_zero,approx_zero] using he 0
  have e := extrapolate hq r p hp
  have eq (i : ℕ) : p.eval (node q i) = approx r f (q*(i+1)^2) := by
    rw [← he]
    congr 1
    unfold node
    push_cast
    rfl
  simp only [e₀,eq] at e
  rw [e]
  refine (sum_mul_sq_le_sq_mul_sq _ _ (fun i => approx r f (q*(i+1)^2))).trans
    (mul_le_mul_of_nonneg_right ?_ (sum_nonneg fun _ _ => sq_nonneg _))
  calc
    _ ≤ ∑ _i ∈ range r, (2:ℝ)^2 := by
      refine sum_le_sum fun i hi => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (coefficient_le hq (mem_range.mp hi)) _
    _ = _ := by rw [sum_const,card_range,nsmul_eq_mul]; ring

theorem sample (hr : 1 ≤ r) (hq : 0 < q) (hd : q*r^2 ≤ D) (f : ℕ → ℝ) :
    f 0 ^ 2 ≤ 8*(r:ℝ)*((∑ i ∈ range r, f (q*(i+1)^2)^2) +
      r*((D:ℝ)^(2*r-1)*∑ i ∈ range D, (Δ_[1]^[r] f i)^2)) := by
  refine (nodes hr hq f).trans ?_
  let E := (D:ℝ)^(2*r-1)*∑ i ∈ range D, (Δ_[1]^[r] f i)^2
  have h (i : ℕ) (hi : i ∈ range r) :
      approx r f (q*(i+1)^2)^2 ≤ 2*(f (q*(i+1)^2)^2 + E) := by
    have hx : q*(i+1)^2 ≤ D :=
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (mem_range.mp hi) _)).trans hd
    have he : (f (q*(i+1)^2) - approx r f (q*(i+1)^2))^2 ≤ E := error hr f hx
    nlinarith only [he,sq_nonneg (2*f (q*(i+1)^2) - approx r f (q*(i+1)^2))]
  refine (mul_le_mul_of_nonneg_left (sum_le_sum h) (by positivity : 0 ≤ 4*(r:ℝ))).trans_eq ?_
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold E
  ring

/-- An endpoint bound from all lattice values and the top difference. -/
theorem evaluate (hr : 1 ≤ r) (hd : Q*r^2 ≤ D) (f : ℕ → ℝ) :
    (Q:ℝ) * f 0 ^ 2 ≤ 8*(r:ℝ)^2*((∑ i ∈ range (D+1), f i^2) +
      (D:ℝ)^(2*r)*∑ i ∈ range D, (Δ_[1]^[r] f i)^2) := by
  have h (q) (hq : q ∈ range Q) := sample hr (Nat.succ_pos q)
    ((Nat.mul_le_mul_right _ (mem_range.mp hq)).trans hd) f
  have he := sum_le_sum h
  rw [sum_const,card_range,nsmul_eq_mul,← mul_sum,sum_add_distrib,sum_const,card_range,
    nsmul_eq_mul,sum_comm] at he
  have ha (i) (hi : i ∈ range r) :
      ∑ q ∈ range Q, f ((q+1)*(i+1)^2)^2 ≤ ∑ l ∈ range (D+1), f l^2 := by
    refine sum_le_sum_of_injOn (fun q => (q+1)*(i+1)^2) ?_ ?_ (fun _ _ => le_rfl)
      (fun _ _ _ => sq_nonneg _)
    · exact (show Function.Injective (fun q => (q+1)*(i+1)^2) from
        fun _ _ h => Nat.succ.inj (Nat.eq_of_mul_eq_mul_right (by positivity) h)).injOn
    · intro q hq
      obtain ⟨q,hq₀,rfl⟩ := mem_image.mp hq
      exact mem_range.mpr (Nat.lt_succ_of_le ((Nat.mul_le_mul (mem_range.mp hq₀)
        (Nat.pow_le_pow_left (mem_range.mp hi) _)).trans hd))
  have hQ : (Q:ℝ) ≤ D := by
    exact_mod_cast (Nat.le_mul_of_pos_right Q (show 0 < r^2 by positivity)).trans hd
  have hs : 0 ≤ ∑ i ∈ range D, (Δ_[1]^[r] f i)^2 := sum_nonneg fun _ _ => sq_nonneg _
  have hpow : (D:ℝ)^(2*r) = (D:ℝ)^(2*r-1)*(D:ℝ) := by
    rw [← pow_succ,show 2*r-1+1=2*r by omega]
  refine he.trans (le_trans (mul_le_mul_of_nonneg_left (add_le_add (sum_le_sum ha)
    (mul_le_mul_of_nonneg_right hQ (by positivity))) (by positivity)) ?_)
  rw [sum_const,card_range,nsmul_eq_mul,hpow]
  exact le_of_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Terminal.Distinct
end
