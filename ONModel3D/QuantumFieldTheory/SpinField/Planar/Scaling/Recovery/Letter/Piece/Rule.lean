module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Piece.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Letter.Quantize.Variation

/-! A fixed positive probability rule on the readout vector.
The Lipschitz constant of the entire table is independent of the
number of cells in the quantization. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece

open MeasureTheory
open UniqueCFT.Report (Law)
open Quantize (Plan)
open Change (free)
local notation "Ω" => SpinConfiguration 2

variable {q r : ℕ} {m : ℝ} {H : Type} [Fintype H] [MeasurableSpace H]
    [MeasurableSingletonClass H] (P : Plan H (volume : Measure (Heights q)))

def rule (r : ℕ) (m : ℝ) (u : Vector q r) : Law (P.Alphabet (Row q r × Fin 2)) :=
  (P.partition _).law (F := table q r m u)
    ((continuous_table q r m).measurable.comp measurable_prodMk_left)

def slope (q r : ℕ) (m : ℝ) := Quantize.Shift.constant (Row q r) * Real.sqrt (2*m)

theorem slope_pos (q r : ℕ) (hm : 0 < m) : 0 < slope q r m :=
  mul_pos (Quantize.Shift.constant_pos _) (Real.sqrt_pos.mpr (by positivity))

theorem table_le (hm : 0 < m) (u t : Vector q r) (e : Heights q) :
    ‖table q r m t e - table q r m u e‖ ≤ Real.sqrt (2*m) * ‖t-u‖ := by
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun k => ?_
  rw [Pi.sub_apply,table,table,← mul_sub,norm_mul,
    Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  refine mul_le_mul (Real.sqrt_le_sqrt ?_) (norm_le_pi_norm (t-u) k)
    (norm_nonneg _) (Real.sqrt_nonneg _)
  rw [mul_comm 2]
  exact mul_le_mul_of_nonneg_left
    ((add_le_add le_rfl (e k.1.1).property.2).trans_eq one_add_one_eq_two) hm.le

theorem rule_le (hm : 0 < m) (u t : Vector q r) :
    (∑ w, |(rule P r m u).mass w - (rule P r m t).mass w|) ≤ slope q r m * ‖t-u‖ := by
  have hs (x) : Measurable (table q r m x) :=
    (continuous_table q r m).measurable.comp measurable_prodMk_left
  rw [slope,mul_assoc]
  exact (P.partition _).variation (hs u) (hs t) (table_le hm u t)

theorem rule_continuous (hm : 0 < m) (w : P.Alphabet (Row q r × Fin 2)) :
    Continuous fun u => (rule P r m u).mass w := by
  have hl : LipschitzWith (Real.toNNReal (slope q r m)) (fun u => (rule P r m u).mass w) := by
    refine LipschitzWith.of_dist_le_mul fun u t => ?_
    rw [Real.coe_toNNReal _ (slope_pos q r hm).le,Real.dist_eq,dist_eq_norm,norm_sub_rev u t]
    exact (Finset.single_le_sum (f := fun a =>
      |(rule P r m u).mass a - (rule P r m t).mass a|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ w)).trans (rule_le P hm u t)
  exact hl.continuous

theorem law_close {c : Site} {L : ℕ} {V : Finset Site} {δ : ℝ}
    (hm : 0 < m) (X Y : Letter.Window (Vector q r) c L)
    (h : ∀ v ∈ V, ∀ i ∈ StatisticalMechanics.move v (box 3),
      Integrable (fun σ => ‖Y.read i σ - X.read i σ‖) (free c L v).toMeasure ∧
      (∫ σ, ‖Y.read i σ - X.read i σ‖ ∂(free c L v).toMeasure) ≤ δ) :
    (X.sensor P (continuous_table q r m).measurable).Close
      (Y.sensor P (continuous_table q r m).measurable) V (slope q r m * δ) := by
  intro v hv i hi
  obtain ⟨ha,hb⟩ := h v hv i hi
  have hs := continuous_table q r m
  refine (integral_mono (((X.sensor P hs.measurable).distance_test
    (Y.sensor P hs.measurable) i).integrable _)
    (ha.const_mul (slope q r m)) (fun σ => rule_le P hm (X.read i σ) (Y.read i σ))).trans ?_
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left hb (slope_pos q r hm).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Letter.Piece
end
