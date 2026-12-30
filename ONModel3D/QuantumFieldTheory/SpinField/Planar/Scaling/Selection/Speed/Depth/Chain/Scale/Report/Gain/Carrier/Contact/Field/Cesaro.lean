module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Decay.Lateral
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Double sums over a square of a function of the difference, divided by
the area, tend to the sum over the whole plane. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact

open Filter Finset
open Pinned (window)
open scoped Classical Topology

private theorem mem_window {n : ℕ} {p : ℤ × ℤ} :
    p ∈ window n ↔ (-(n:ℤ) ≤ p.1 ∧ p.1 ≤ n) ∧ -(n:ℤ) ≤ p.2 ∧ p.2 ≤ n := by
  rw [window,mem_product,mem_Icc,mem_Icc]

private theorem card_window (n : ℕ) : ((window n).card:ℝ) = (2*n+1)^2 := by
  have h : (Icc (-(n:ℤ)) n).card = 2*n+1 := by
    rw [Int.card_Icc]
    omega
  rw [window,card_product,h]
  push_cast
  ring

/-- The share of the points which stay in the square after a shift. -/
private def share (n : ℕ) (z : ℤ × ℤ) : ℝ :=
  ((2*n+1:ℝ)^2)⁻¹ * ((window n).filter fun p => p+z ∈ window n).card

private theorem share_le (n : ℕ) (z : ℤ × ℤ) : 0 ≤ share n z ∧ share n z ≤ 1 := by
  refine ⟨by unfold share; positivity,?_⟩
  rw [share,inv_mul_le_iff₀ (by positivity),mul_one,← card_window]
  exact_mod_cast card_filter_le _ _

private theorem share_tendsto (z : ℤ × ℤ) : Tendsto (fun n => share n z) atTop (𝓝 1) := by
  let r := max z.1.natAbs z.2.natAbs
  have h₁ : Tendsto (fun n : ℕ => (1 - 2*(r:ℝ)*((n:ℝ))⁻¹)) atTop (𝓝 1) := by
    simpa using (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (2*(r:ℝ)) |>.const_sub 1
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h₁ tendsto_const_nhds ?_ (.of_forall fun n => (share_le n z).2)
  filter_upwards [eventually_ge_atTop (r+1)] with n hn
  have h₂ : window (n-r) ⊆ (window n).filter fun p => p+z ∈ window n := by
    intro p hp
    have hp' := mem_window.mp hp
    have h₃ : (z.1.natAbs:ℤ) ≤ r := by exact_mod_cast le_max_left _ _
    have h₄ : (z.2.natAbs:ℤ) ≤ r := by exact_mod_cast le_max_right _ _
    refine mem_filter.mpr ⟨mem_window.mpr ?_,mem_window.mpr ?_⟩
    · constructor <;> constructor <;> omega
    · rw [Prod.fst_add,Prod.snd_add]
      constructor <;> constructor <;> omega
  have h₃ : ((window (n-r)).card:ℝ) ≤ ((window n).filter fun p => p+z ∈ window n).card :=
    Nat.cast_le.mpr (card_le_card h₂)
  rw [card_window,Nat.cast_sub (by omega)] at h₃
  rw [share,inv_mul_eq_div,le_div_iff₀ (by positivity)]
  refine le_trans ?_ h₃
  have hn₀ : (0:ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hr : (0:ℝ) ≤ r := Nat.cast_nonneg r
  have e₁ : (r:ℝ)*(n:ℝ)⁻¹*n = r := by field_simp
  have e₂ : 0 ≤ (r:ℝ)*(n:ℝ)⁻¹ := by positivity
  nlinarith only [e₁,e₂,hn₀,hr]

theorem cesaro {c : ℤ × ℤ → ℝ} (hc : Summable c) :
    Tendsto (fun n : ℕ => ((2*n+1:ℝ)^2)⁻¹ * ∑ p ∈ window n, ∑ q ∈ window n, c (q-p)) atTop (𝓝 (∑' z, c z)) := by
  have he (n : ℕ) : ((2*n+1:ℝ)^2)⁻¹ * ∑ p ∈ window n, ∑ q ∈ window n, c (q-p) = ∑' z, share n z * c z := by
    have h₁ (p : ℤ × ℤ) : ∑ q ∈ window n, c (q-p) = ∑' z, if p+z ∈ window n then c z else 0 := by
      have h₂ := (Equiv.addLeft p).tsum_eq fun q => if q ∈ window n then c (q-p) else 0
      simp only [Equiv.coe_addLeft,add_sub_cancel_left] at h₂
      rw [h₂,tsum_eq_sum (s := window n) fun q hq => ite_eq_right hq]
      exact sum_congr rfl fun q hq => (ite_eq_left hq).symm
    have hs (p : ℤ × ℤ) : Summable fun z => if p+z ∈ window n then c z else 0 := by
      refine Summable.of_norm_bounded hc.norm fun z => ?_
      split_ifs
      · exact le_rfl
      · rw [norm_zero]
        exact norm_nonneg _
    simp only [h₁]
    rw [← Summable.tsum_finsetSum fun p _ => hs p,← tsum_mul_left]
    refine tsum_congr fun z => ?_
    rw [share,mul_assoc,← sum_filter,sum_const,nsmul_eq_mul]
  simp only [he]
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop) (f := fun n z => share n z * c z)
    (g := fun z => 1 * c z) (bound := fun z => ‖c z‖) hc.norm
    (fun z => (share_tendsto z).mul_const (c z)) (.of_forall fun n z => by
      rw [norm_mul,Real.norm_of_nonneg (share_le n z).1]
      exact mul_le_of_le_one_left (norm_nonneg _) (share_le n z).2)
  simpa only [one_mul] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact
end
