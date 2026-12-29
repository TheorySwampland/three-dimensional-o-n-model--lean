module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Four
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian.Update.Array

/-! The order-four budget is available after summation of the
individual norms. In particular one can apply the scalar decay
estimate to each second-order Taylor remainder separately. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian

open Critical Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Mesh.Root
open Contact (ScalarTest)

local notation "Ω" => SpinConfiguration 2

namespace Update

variable (N : Nets) (W : Grid.Window) (d : Length.Band) {M : ℝ} {r : ℕ} {μ : Grid.Law}

theorem sum_restored (hc : N.Comparable) (c : Part) (b : Bool)
    (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Input d r μ) :
    (∑ u ∈ box r, lpNorm (N.restored W (XY.freeState d) c b u) 4 μ.toMeasure) ≤
      N.intensity b * (massPrice N W 4 * M^27) := by
  let V := N.changes W (XY.freeState d) c b
  let F := fun u ω => N.intensity b • V ω u
  let π := (N.palmLaw b).toMeasure
  have ht (u) : N.restored W (XY.freeState d) c b u = Mesh.Root.mean π (F u) := by
    funext σ
    simp only [Nets.restored,restore,Mesh.Root.mean,π,F,V,Pi.smul_apply,smul_eq_mul,
      integral_const_mul]
  have hh (ω u) := uniform N W d hc (by decide : 1 ≤ 4) c b hr hM ω u
  have ht' := N.intensity_pos b
  simp_rw [ht]
  refine sum_mean_le π (B := N.intensity b *
    (Nets.capacity N.k * M ^ 3 * (2 * N.fixedCost W (XY.freeState d) r M)))
    ?_ ?_ (fun u ω => (hh ω u).continuous.const_smul _) ?_ ?_
  · intro u
    exact (N.measurable_changes W (XY.freeState d) c b u).const_smul _
  · intro u ω σ
    simp only [F,Pi.smul_apply,smul_eq_mul,abs_mul,abs_of_pos ht']
    exact mul_le_mul_of_nonneg_left ((hh ω u).pointwise σ) ht'.le
  · intro u
    rw [← ht]
    exact (restored_local N W d hc c b hr u).1
  intro ω
  have ha (u) : lpNorm (F u ω) 4 μ.toMeasure ≤
      N.intensity b * (N.incidence ω b u * (2 * (price N W 4 * M ^ 24))) := by
    unfold F
    rw [lpNorm_const_smul,show ∀ x : ℝ, (↑‖x‖₊ : ℝ) = ‖x‖ from fun _ => rfl,
      Real.norm_eq_abs,abs_of_pos ht']
    have h := (changes_estimate N W d hc (by decide : 1 ≤ 4) c b hr hM ω u).moment μ hμ
    rw [Nat.cast_ofNat] at h
    exact mul_le_mul_of_nonneg_left h ht'.le
  refine (Finset.sum_le_sum (fun u _ => ha u)).trans ?_
  rw [← Finset.mul_sum,← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_left ?_ ht'.le
  have hp := price_pos N W 4
  refine (mul_le_mul_of_nonneg_right (N.incidence_sum hc hM ω b (box r))
    (by positivity : 0 ≤ 2 * (price N W 4 * M ^ 24))).trans_eq ?_
  unfold massPrice
  ring

theorem sum_difference (hc : N.Comparable) (c : Part)
    (hr : 2 * N.reach ≤ r) (hM : ∀ b, N.depth b ≤ M)
    (hμ : Input d r μ) :
    (∑ u ∈ box r, lpNorm (N.difference W (XY.freeState d) c u) 4 μ.toMeasure) ≤
      (N.intensity true + N.intensity false) * (massPrice N W 4 * M^27) := by
  rw [add_mul]
  refine le_trans ?_ (add_le_add (sum_restored N W d hc c true hr hM hμ)
    (sum_restored N W d hc c false hr hM hμ))
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun u _ =>
    lpNorm_sub_le ((restored_local N W d hc c true hr u).1.memLp_of_hasCompactSupport
      (.of_compactSpace _)) (by norm_num)

end Update

namespace Design.Pair

variable {d : Design} {a : Spacing} {j : ℕ} {N : Nets}
    (h : d.Pair a j N) (b : Length.Band) (c : Part)

include h in
theorem sum_cost {μ : Grid.Law} (hμ : Gaussian.Update.Input b (2*N.reach) μ) :
    (∑ u ∈ box (2*N.reach), lpNorm (d.increment N b c u) 4 μ.toMeasure) ≤
      d.arrayCost 4 * (span a (j+1))⁻¹ ^ 3 * d.trim (j+1)^27 := by
  have hi := N.intensity_sum h.scales.coarse h.scales.fine h.scales.adjacent
  rw [length_at] at hi
  have hh := Gaussian.Update.massPrice_pos N d.window 4
  have hm := d.trim_one (j+1)
  refine (Gaussian.Update.sum_difference N d.window b h.scales.comparable c
    le_rfl h.depth hμ).trans ?_
  refine (mul_le_mul_of_nonneg_right hi (by positivity :
    0 ≤ Gaussian.Update.massPrice N d.window 4 * (4*d.trim (j+1))^27)).trans_eq ?_
  rw [Gaussian.Update.massPrice,Gaussian.Update.price,h.count,mul_pow (4:ℝ)]
  unfold arrayCost
  ring

end Design.Pair

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Scalar.Root.Gaussian
