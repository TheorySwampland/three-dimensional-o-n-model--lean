module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Passage.Column

/-! A single comparison on full child words controls corrected output
probabilities at every scale, even when their active cells grow. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration

open Filter Finset Reference Carrier
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter (Word)
open Recovery.Letter.Restart.Symmetry (Group3)
open Meet.Terminal (rule)
open scoped Classical Topology

variable {A : Type} [Fintype A] {m M : ℕ} {K : Channel (width m) A}
    {hc : Meet.Mixing.Interior K} {β : Group3 →* Equiv.Perm A} {D : ℝ}

/-- Uniform control of the corrected transition at each depth. -/
structure Series (β : Group3 →* Equiv.Perm A) (hc : Meet.Mixing.Interior K) (M : ℕ) (D : ℝ) where
  channel : ℕ → Channel (width m) A
  interior : ∀ i, Meet.Mixing.Interior (channel i)
  respects : ∀ i, Tier.Respects β (channel i)
  half : ∀ i (w : Word A m) a, (rule hc 0 w).mass a / 2 ≤ (rule (interior i) 0 w).mass a
  rows : ∀ i (w : Word A m),
    ∑ a, |(rule (interior i) 0 w).mass a - (rule hc 0 w).mass a| ≤
      D * (((width m:ℝ)^M)⁻¹)^i

namespace Series

variable (s : Series β hc M D)

theorem entry (i : ℕ) (w : Word A m) (a : A) :
    |(rule (s.interior i) 0 w).mass a - (rule hc 0 w).mass a| ≤
      D * (((width m:ℝ)^M)⁻¹)^i :=
  (single_le_sum (f := fun b => |(rule (s.interior i) 0 w).mass b - (rule hc 0 w).mass b|)
    (fun _ _ => abs_nonneg _) (mem_univ a)).trans (s.rows i w)

theorem lower [Nonempty A] :
    ∃ κ > (0:ℝ), ∀ i (w : Word A m) a, κ ≤ (rule (s.interior i) 0 w).mass a := by
  obtain ⟨κ,hκ,h⟩ := K.positive
  exact ⟨κ/2,half_pos hκ,fun i w a =>
    (div_le_div_of_nonneg_right (h _ a) (by norm_num : (0:ℝ) ≤ 2)).trans (s.half i w a)⟩

theorem approaches (hm : 0 < m) (hM : 0 < M) :
    Passage.Approaches atTop s.interior hc := by
  have hw : (1:ℝ) < width m := by exact_mod_cast (show 1 < width m by unfold width; omega)
  have hr := one_lt_pow₀ hw hM.ne'
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by positivity : 0 ≤ ((width m:ℝ)^M)⁻¹) (inv_lt_one_of_one_lt₀ hr)).const_mul D
  rw [mul_zero] at ht
  intro w a
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [ht.eventually_lt_const hε] with i hi
  rw [Real.dist_eq]
  exact (s.entry i w a).trans_lt hi

end Series

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration
end
