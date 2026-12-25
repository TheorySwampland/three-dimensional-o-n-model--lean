module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableHolder
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableLipschitz
public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange.TableBound
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-! Replace a table of squared radii by another table which is not much smaller at
any site. Hölder's inequality compares the two increases at the cost of a factor
in the rotation and of the distance of the tables,
research/critical-state/work/moderate.md, sections 7.1 and 7.3. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange

open MeasureTheory LeeYang PhaseDiagram
open LayerBridge.Capacity (exchange)
open Large.Plane
open scoped ComplexConjugate

theorem rpow_sub_one_le {κ Q : ℝ} (hκ : 0 < κ) (hQ : 1 ≤ Q) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ q ∈ Set.Icc 0 Q, |q ^ κ - 1| ≤ B * |q - 1| := by
  have hc : ContinuousOn (fun q : ℝ => κ * q ^ (κ-1)) (Set.Icc (1/2) Q) :=
    continuousOn_const.mul (continuousOn_id.rpow_const fun q hq =>
      .inl (lt_of_lt_of_le (by norm_num) hq.1).ne')
  obtain ⟨B,hB⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  refine ⟨max B 2,le_max_of_le_right zero_le_two,fun q hq => ?_⟩
  rcases le_total q (1/2) with h | h
  · have h1 : q ^ κ ≤ 1 := Real.rpow_le_one hq.1 (h.trans (by norm_num)) hκ.le
    have h2 := Real.rpow_nonneg hq.1 κ
    rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (by linarith only [h])]
    have h3 := mul_le_mul_of_nonneg_right (le_max_right B 2)
      (by linarith only [h] : 0 ≤ -(q-1))
    linarith only [h2, h3, h]
  · have hd (r : ℝ) (hr : r ∈ Set.Icc (1/2) Q) :
        HasDerivAt (fun q : ℝ => q ^ κ) (κ * r ^ (κ-1)) r :=
      Real.hasDerivAt_rpow_const (.inl (lt_of_lt_of_le (by norm_num) hr.1).ne')
    have h1 := (convex_Icc (1/2) Q).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun r hr => (hd r hr).hasDerivWithinAt) hB ⟨by norm_num,hQ⟩ ⟨h,hq.2⟩
    simp only [Real.one_rpow, Real.norm_eq_abs] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _))

/-- The increase of a table is stable under a safe replacement of the squared radii. -/
theorem gain_stable (D : ℝ) {p c : ℝ} (hp : 1 < p) (hc : 0 < c) (hc1 : c ≤ 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (I E : Type) [Fintype I] [Fintype E] [DecidableEq I] (u v : E → I)
      (J : E → ℝ), (∀ e, u e ≠ v e) → (∀ e, 0 ≤ J e) →
      (∀ i, ∑ e, (if u e = i ∨ v e = i then J e else 0) ≤ D) →
      ∀ y w : I → ℝ, (∀ i, 0 ≤ y i ∧ y i ≤ 1) → (∀ i, 0 ≤ w i ∧ w i ≤ 1) →
        (∀ i, c * y i ≤ w i) → ∀ t : E → ℝ,
          p * tableGain u v J t y ≤
            tableGain u v J (fun e => p * t e) w + C * ∑ i, |w i - y i| := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp1 : 0 < p - 1 := sub_pos.mpr hp
  let κ := 1 / (p-1)
  have hκ : 0 < κ := div_pos one_pos hp1
  have hQ : 1 ≤ c⁻¹ := (one_le_inv₀ hc).mpr hc1
  obtain ⟨B,hB,hb⟩ := rpow_sub_one_le hκ hQ
  let R := (c⁻¹) ^ κ
  have hR : 1 ≤ R := Real.one_le_rpow hQ hκ.le
  refine ⟨D^2 * R / 2 * (1 + (p-1) * (B * c⁻¹)),by positivity,?_⟩
  intro I E _ _ _ u v J huv hJ hD y w hy hw hyw t
  let q (i : I) := y i / w i
  have hq (i : I) : q i ∈ Set.Icc 0 c⁻¹ := by
    refine ⟨div_nonneg (hy i).1 (hw i).1,?_⟩
    rcases (hw i).1.eq_or_lt with h | h
    · simp only [q, ← h, div_zero]
      exact (inv_pos.mpr hc).le
    · rw [div_le_iff₀ h, inv_mul_eq_div, le_div_iff₀ hc, mul_comm]
      exact hyw i
  have hqy (i : I) : q i * w i = y i := by
    rcases (hw i).1.eq_or_lt with h | h
    · have h1 := hyw i
      rw [← h] at h1
      have h2 : y i = 0 := le_antisymm (nonpos_of_mul_nonpos_right h1 hc) (hy i).1
      rw [← h, h2, mul_zero]
    · exact div_mul_cancel₀ _ h.ne'
  let z (i : I) := y i * q i ^ κ
  have hz (i : I) : 0 ≤ z i ∧ z i ≤ R := by
    have h1 := Real.rpow_nonneg (hq i).1 κ
    refine ⟨mul_nonneg (hy i).1 h1,?_⟩
    exact (mul_le_of_le_one_left h1 (hy i).2).trans
      (Real.rpow_le_rpow (hq i).1 (hq i).2 hκ.le)
  have hzy (i : I) : |z i - y i| ≤ B * c⁻¹ * |w i - y i| := by
    have h1 : z i - y i = y i * (q i ^ κ - 1) := by
      simp only [z]
      ring
    have h2 : y i * |q i - 1| = q i * |w i - y i| := by
      have h3 : y i * (q i - 1) = -(q i * (w i - y i)) := by linear_combination hqy i
      calc
        _ = |y i * (q i - 1)| := by rw [abs_mul, abs_of_nonneg (hy i).1]
        _ = _ := by rw [h3, abs_neg, abs_mul, abs_of_nonneg (hq i).1]
    rw [h1, abs_mul, abs_of_nonneg (hy i).1]
    calc
      _ ≤ y i * (B * |q i - 1|) := mul_le_mul_of_nonneg_left (hb _ (hq i)) (hy i).1
      _ = B * (y i * |q i - 1|) := by ring
      _ = B * (q i * |w i - y i|) := by rw [h2]
      _ ≤ B * (c⁻¹ * |w i - y i|) := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hq i).2 (abs_nonneg _)) hB
      _ = _ := by ring
  let θ := 1 / p
  have h0 : 0 ≤ θ := (div_pos one_pos hp0).le
  have h1 : θ ≤ 1 := (div_le_one hp0).mpr hp.le
  have hθ : κ * (1-θ) = θ := by
    simp only [κ, θ]
    field_simp
  have hθ1 : 0 < 1 - θ := sub_pos.mpr ((div_lt_one hp0).mpr hp)
  have hθ0 : 0 < θ := div_pos one_pos hp0
  have hyz (i : I) : y i ≤ w i ^ θ * z i ^ (1-θ) := by
    refine le_of_eq ?_
    rcases (hw i).1.eq_or_lt with h | h
    · have h2 : y i = 0 := by rw [← hqy i, ← h, mul_zero]
      rw [h2, ← h, Real.zero_rpow hθ0.ne', zero_mul]
    · simp only [z]
      rw [Real.mul_rpow (hy i).1 (Real.rpow_nonneg (hq i).1 _), ← Real.rpow_mul (hq i).1, hθ]
      have h3 : w i ^ θ * q i ^ θ = y i ^ θ := by
        rw [← Real.mul_rpow h.le (hq i).1, mul_comm, hqy]
      have h4 : y i ^ θ * y i ^ (1-θ) = y i := by
        rw [← Real.rpow_add_of_nonneg (hy i).1 h0 hθ1.le, add_sub_cancel, Real.rpow_one]
      calc
        _ = y i ^ θ * y i ^ (1-θ) := h4.symm
        _ = w i ^ θ * q i ^ θ * y i ^ (1-θ) := by rw [h3]
        _ = _ := by ring
  have hs (i : I) : √(y i) ≤ √(w i) ^ θ * √(z i) ^ (1-θ) := by
    have h2 : √(w i ^ θ * z i ^ (1-θ)) = √(w i) ^ θ * √(z i) ^ (1-θ) := by
      rw [Real.sqrt_mul (Real.rpow_nonneg (hw i).1 _)]
      simp only [Real.sqrt_eq_rpow]
      rw [← Real.rpow_mul (hw i).1, ← Real.rpow_mul (hz i).1, ← Real.rpow_mul (hw i).1,
        ← Real.rpow_mul (hz i).1, mul_comm θ, mul_comm (1-θ)]
    exact (Real.sqrt_le_sqrt (hyz i)).trans_eq h2
  have h := table_holder (charge u v)
    (A := ![edgeTable u v J w,edgeTable u v J y,edgeTable u v J z])
    (a := ![Sum.elim (fun e => p * t e) 0,Sum.elim t 0,0]) (fun k => by
      fin_cases k <;> exact edgeTable_nonneg hJ _) h0 h1 (fun k => by
        change edgeTable u v J y k ≤ edgeTable u v J w k ^ θ * edgeTable u v J z k ^ (1-θ)
        cases k with
        | inr i =>
          simp only [edgeTable, Sum.elim_inr, Pi.zero_apply]
          rw [Real.zero_rpow hθ0.ne', zero_mul]
        | inl e =>
          simp only [edgeTable, Sum.elim_inl]
          have hn (r : ℝ) := Real.sqrt_nonneg r
          rw [Real.mul_rpow (hJ e) (mul_nonneg (hn _) (hn _)),
            Real.mul_rpow (hJ e) (mul_nonneg (hn _) (hn _)), Real.mul_rpow (hn _) (hn _),
            Real.mul_rpow (hn _) (hn _)]
          have hj : J e ^ θ * J e ^ (1-θ) = J e := by
            rw [← Real.rpow_add_of_nonneg (hJ e) h0 hθ1.le, add_sub_cancel, Real.rpow_one]
          have hm := mul_le_mul (hs (u e)) (hs (v e)) (hn _)
            (mul_nonneg (Real.rpow_nonneg (hn _) _) (Real.rpow_nonneg (hn _) _))
          refine (mul_le_mul_of_nonneg_left hm (hJ e)).trans_eq ?_
          nth_rewrite 1 [← hj]
          ring) (fun k => by
        change (Sum.elim t 0 : E ⊕ I → ℝ) k =
          θ * (Sum.elim (fun e => p * t e) 0 : E ⊕ I → ℝ) k + (1-θ) * 0
        cases k with
        | inr i => simp
        | inl e =>
          simp only [Sum.elim_inl, θ]
          field_simp
          ring)
  change Real.log (tablePartition (charge u v) (edgeTable u v J y) (Sum.elim t 0)).re ≤
    θ * Real.log (tablePartition (charge u v) (edgeTable u v J w)
      (Sum.elim (fun e => p * t e) 0)).re +
        (1-θ) * Real.log (tablePartition (charge u v) (edgeTable u v J z) 0).re at h
  rw [tablePartition_zero, Complex.ofReal_re] at h
  have hl (s : E → ℝ) (x : I → ℝ) :
      Real.log (tablePartition (charge u v) (edgeTable u v J x) (Sum.elim s 0)).re =
        tableGain u v J s x + tableLog u v J x := by
    have h2 := XY.partition_pos (charge u v) (edgeTable u v J x) 1
    have h3 := h2.trans_le (partition_le_table (charge u v)
      (edgeTable_nonneg (u := u) (v := v) hJ x) (Sum.elim s 0))
    rw [tableGain, tableRatio, Real.log_div h3.ne' h2.ne', tableLog, sub_add_cancel]
  rw [hl, hl] at h
  change _ ≤ _ + (1-θ) * tableLog u v J z at h
  have hpθ : p * θ = 1 := mul_one_div_cancel hp0.ne'
  have h2 := mul_le_mul_of_nonneg_left h hp0.le
  have hR0 : 0 ≤ R := zero_le_one.trans hR
  have h3 := (le_abs_self _).trans (tableLog_lipschitz huv hJ hR0 hD
    (fun i => ⟨(hy i).1,(hy i).2.trans hR⟩) (fun i => ⟨(hw i).1,(hw i).2.trans hR⟩))
  have h4 := (le_abs_self _).trans (tableLog_lipschitz huv hJ hR0 hD
    (fun i => ⟨(hy i).1,(hy i).2.trans hR⟩) hz)
  have h5 : ∑ i, |z i - y i| ≤ B * c⁻¹ * ∑ i, |w i - y i| := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun i _ => hzy i
  have h6 := mul_le_mul_of_nonneg_left
    (h4.trans (mul_le_mul_of_nonneg_left h5 (by positivity : 0 ≤ D^2 * R / 2))) hp1.le
  have h7 : p * (θ * (tableGain u v J (fun e => p * t e) w + tableLog u v J w) +
      (1-θ) * tableLog u v J z) = tableGain u v J (fun e => p * t e) w + tableLog u v J w +
        (p-1) * tableLog u v J z := by
    linear_combination (tableGain u v J (fun e => p * t e) w + tableLog u v J w -
      tableLog u v J z) * hpθ
  rw [h7] at h2
  linarith only [h2, h3, h6]

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Exchange
end
