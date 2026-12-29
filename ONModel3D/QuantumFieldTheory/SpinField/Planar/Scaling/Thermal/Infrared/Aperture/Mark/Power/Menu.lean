module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power.Menu.Panel
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Long.Cone.Calm.Moment
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Pay for the maximum occupation over the dyadic tiling.
There are exactly eight to the power n cells. This changes
the single-cell exponent from m minus three to m minus six. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power

open Filter MeasureTheory NonGaussian Bridge Bridge.Chain
open StatisticalMechanics.PhaseDiagram
open Scaling.Record
open Contact (clock window)
open Critical (slidingConstant slidingConstant_pos)
open scoped ENNReal Classical

variable {v N i n m : ℕ} {C : ℝ} (τ : Length.Band)
local notation "ν" => XY.freeState τ
local notation "G" => Clock.graph τ N

open NonGaussian.Long.Cone.Calm (cellMax measurable_cellMax)
open Adaptive (tile tiles tile_sub sup_pow_le)
open Prediction (observedSites)
open Relative (block)
open Length (g)

private theorem tiles_count (n : ℕ) : ((tiles n).card : ℝ) = ((2:ℝ)^n)^3 := by
  simp [tiles,Fintype.card_piFinset,Int.card_Ico]
  rw [← show ((2:ℕ):ℤ) = 2 by norm_num,← Nat.cast_pow,Int.toNat_natCast]
  norm_cast

private theorem cells (hm : 7 ≤ m) {o : Site}
    (a b : ↥(box N)) (hB : block o (i+n) ⊆ box N)
    (he : ∀ g ∈ tiles n, (field N).power (Marked.law G 1 a b) (tile o i g) m ≤ C) :
    (∫⁻ t, cellMax o i n (t 0) ^ m ∂Marked.law G 1 a b) ≤
      ENNReal.ofReal (((2:ℝ)^n)^3 * C) := by
  let T (g : Fin 3 → ℤ) := observedSites (box N) (tile o i g)
  have ht (g : Fin 3 → ℤ) : Measurable fun r : ↥(box N) → ℝ =>
      ENNReal.ofReal (Marked.stay (T g) r ^ m) := by
    unfold Marked.stay
    fun_prop
  refine le_trans (b := ∫⁻ t, ∑ g ∈ tiles n, ENNReal.ofReal (Marked.stay (T g) (t 0) ^ m)
    ∂Marked.law G 1 a b) ?_ ?_
  · refine lintegral_mono_ae ?_
    filter_upwards [Marked.law_bound G a b zero_le_one] with t hb
    refine (sup_pow_le _ (by omega)).trans (Finset.sum_le_sum fun g _ => ?_)
    have hst : 0 ≤ Marked.stay (T g) (t 0) := Finset.sum_nonneg fun y _ => sub_nonneg.mpr (hb.2 y)
    rw [ENNReal.ofReal_pow hst]
  rw [lintegral_finsetSum (f := fun g (t : History ↥(box N)) =>
    ENNReal.ofReal (Marked.stay (T g) (t 0) ^ m)) _ fun g _ => (ht g).comp (measurable_pi_apply 0)]
  have hle (g : Fin 3 → ℤ) (hg : g ∈ tiles n) :
      (∫⁻ t, ENNReal.ofReal (Marked.stay (T g) (t 0) ^ m) ∂Marked.law G 1 a b) ≤
        ENNReal.ofReal C := by
    exact (cell_law τ a b ((tile_sub hg).trans hB) m).trans_le
      (ENNReal.ofReal_le_ofReal (he g hg))
  refine (Finset.sum_le_card_nsmul _ _ _ hle).trans_eq ?_
  rw [nsmul_eq_mul,← ENNReal.ofReal_natCast,← ENNReal.ofReal_mul (Nat.cast_nonneg _),tiles_count]

private theorem pay (hm : 7 ≤ m) (a b : Site) (U : ℝ) :
    ((2:ℝ)^n)^3 * (U * (factor m i * estimate τ m (i+n) a b)) =
      U * clock ν (i+n)^m / ((2:ℝ)^n)^(m-6) * (g τ (i+n) + twoPoint ν (b-a)) := by
  have hf : factor m (i+n) = factor m i * (((2:ℝ)^n)^3 * ((2:ℝ)^n)^(m-6)) := by
    unfold factor
    rw [pow_add,mul_pow,← pow_add,show 3+(m-6) = m-3 by omega]
  rw [estimate,hf]
  have hi := factor_pos m i
  field_simp

theorem menu (h : Bounds) (hm : 7 ≤ m) (ho : Odd m) :
    ∃ U > (0:ℝ), ∀ τ : Length.Band, ∀ v : ℕ, (2:ℝ)^v * Thermal.m τ ≤ 1 →
      ∀ N : ℕ, 2^v ≤ N → ∀ i n : ℕ, i+n = v → ∀ o : Site, block o v ⊆ box N →
        Delay.whole τ v N (fun r => cellMax o i n r ^ m) ≤
          ENNReal.ofReal (U * (clock (XY.freeState τ) v)^m / ((2:ℝ)^n)^(m-6)) := by
  obtain ⟨U,hU,hh⟩ := uniform h.hD hm ho
  refine ⟨U * cost h,mul_pos hU (cost_pos h),?_⟩
  intro b v hv N hN i n he o hB
  subst v
  rw [mul_right_comm U,← div_mul_eq_mul_div]
  have hc := Clock.clock_pos b (i+n)
  refine average b h hv hN (by positivity) ((measurable_cellMax o i n).pow_const m) ?_
  intro x y
  rw [← pay b hm]
  exact cells b hm x y hB fun _ hg => hh b (i+n) (h.record b _ hv) N x y i
    (Nat.le_add_right _ _) _ ((tile_sub hg).trans hB)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Power
end
