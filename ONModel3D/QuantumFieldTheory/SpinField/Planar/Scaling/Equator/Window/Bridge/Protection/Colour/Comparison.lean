module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Trial

/-! One FK crossing estimate controls both colour events. The union
bound uses no independence assumption on the two sets of paths. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian.Bridge (vacuum vacuum_pos)
open NonGaussian.Bridge.Chain (Z Z_top)
open Stress.Fixed.Gap.Arm.Tail
open Critical.AxialComparison MeasureTheory StatisticalMechanics.PhaseDiagram Classical
open scoped ENNReal

variable {I E : Type} [Fintype I] [Fintype E] [DecidableEq I]
    (g : NonGaussian.Bridge.Graph I E) {q : I → ℝ} (B S : I → Prop)

def crossed (q : I → ℝ) (c : Fin 2) (n : Config E) : ℝ≥0∞ :=
  if Across g B S (fun e => decide (0 < n c e)) then weight g q n else 0

theorem crossed_bound (hq : 0 ≤ q)
    (h : FK.total g.left g.right (g.weaken q) (Across g B S) ≤
      (1/4:ℝ) * FK.total g.left g.right (g.weaken q) (fun _ => True)) (c : Fin 2) :
    (∑' n, crossed g B S q c n) ≤ ENNReal.ofReal ((1/4:ℝ) * vacuum g q) := by
  let T := Finset.univ.filter (Across g B S)
  have hh : (∑ b ∈ T, ∫ η, result g q (mask c b) η ∂spinProduct 2 I) ≤ (1/4:ℝ) * vacuum g q := by
    rw [total_record g q c,total_all,mul_left_comm] at h
    exact le_of_mul_le_mul_left h (signCount_pos I)
  have hn (b : E → Bool) : 0 ≤ ∫ η, result g q (mask c b) η ∂spinProduct 2 I := by
    rw [← (integral_sum g q (mask c b)).tsum_eq]
    exact tsum_nonneg (slice_nonneg g q _)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal hh)
  rw [ENNReal.ofReal_sum_of_nonneg (fun b _ => hn b)]
  simp only [← joint_sum]
  have he : (∑ b ∈ T, ∑' n, joint g q (mask c b) n) =
      ∑' n, ∑ b ∈ T, joint g q (mask c b) n :=
    (Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)).symm
  rw [he]
  exact tsum_le_tsum fun n => across_le g c n B S hq

theorem safe_bound (hq : 0 ≤ q)
    (h : FK.total g.left g.right (g.weaken q) (Across g B S) ≤
      (1/4:ℝ) * FK.total g.left g.right (g.weaken q) (fun _ => True)) :
    Z g q / 2 ≤ ∑' n, if Safe g B S n then weight g q n else 0 := by
  have hh (n) : weight g q n ≤ (if Safe g B S n then weight g q n else 0) +
      (crossed g B S q 0 n + crossed g B S q 1 n) := by
    by_cases h₀ : Across g B S (fun e => decide (0 < n 0 e))
    · rw [crossed,ite_eq_left h₀]
      exact le_add_left (le_add_right le_rfl)
    by_cases h₁ : Across g B S (fun e => decide (0 < n 1 e))
    · simp only [crossed,ite_eq_left h₁]
      exact le_add_left (le_add_left le_rfl)
    have hs : Safe g B S n := by intro c; fin_cases c <;> assumption
    rw [ite_eq_left hs]
    exact le_add_right le_rfl
  have hu := tsum_le_tsum hh
  rw [total g hq,tsum_add,tsum_add] at hu
  have h₂ := add_le_add (crossed_bound g B S hq h 0) (crossed_bound g B S hq h 1)
  have hv : 0 ≤ 1 / 4 * vacuum g q := mul_nonneg (by norm_num) (vacuum_pos g q).le
  rw [← ENNReal.ofReal_add hv hv,show 1/4 * vacuum g q + 1/4 * vacuum g q = vacuum g q / 2 by ring,
    ENNReal.ofReal_div_of_pos (by norm_num),ENNReal.ofReal_ofNat] at h₂
  refine (ENNReal.add_le_add_iff_right (ENNReal.div_ne_top (Z_top g q) (by norm_num : (2:ℝ≥0∞) ≠ 0))).mp ?_
  rw [ENNReal.add_halves]
  exact hu.trans (add_le_add le_rfl h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end
