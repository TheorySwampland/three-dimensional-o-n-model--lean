module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Extend.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Charge.Truncation
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.FactorsThrough
import Mathlib.Tactic.Linarith

/-! Paired finite bit records are dense in the square integrable
observations on the joint magnetic sigma algebra. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend

open Critical MeasureTheory Filter QFTInfra.Foundation
open Strong.Magnetic (info info_le)
open Cell (read Row)
open scoped Topology

variable {μ : FieldLaw 2} {U V : Set (Point 2)} {b c : ℕ → Cut} {X : Field 2 → ℝ}
open NonGaussian.Charge.Truncation (clip continuous_clip abs_clip clip_eq abs_clip_le)

private theorem bound {y z : ℝ} (x : ℝ) (h : |y| ≤ |z|) :
    ‖(x - y)^2‖ ≤ 2 * (x^2 + z^2) := by
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have h' : y ^ 2 ≤ z ^ 2 := sq_le_sq.mpr h
  nlinarith only [h', sq_nonneg (x+y)]

private theorem clipped (hX : MemLp X 2 μ.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ, (∫ ω, (X ω - clip k (X ω))^2 ∂μ.toMeasure) < ε := by
  let W (k : ℕ) (ω : Field 2) := (X ω - clip k (X ω)) ^ 2
  have hm (k : ℕ) : AEStronglyMeasurable (W k) μ.toMeasure :=
    (continuous_id.pow 2).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.sub ((continuous_clip k).comp_aestronglyMeasurable
        hX.aestronglyMeasurable))
  have ht : Tendsto (fun k => ∫ ω, W k ω ∂μ.toMeasure) atTop
      (𝓝 (∫ _ : Field 2, (0:ℝ) ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω => 2 * (X ω ^ 2 + X ω ^ 2)) hm
      ((hX.integrable_sq.add hX.integrable_sq).const_mul 2)
      (fun k => .of_forall fun ω => bound _ (abs_clip_le (Nat.cast_nonneg k) _))
      (.of_forall fun ω => ?_)
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop |X ω|] with k hk
    simp [W, clip_eq hk]
  rw [integral_zero] at ht
  exact (ht.eventually_lt_const hε).exists

/-- The two record lengths can be equal. The approximating function
on their product need not factor as a single pair of readings. -/
theorem approximate (hb : Block.Generates U μ b) (hc : Block.Generates V μ c)
    (hm : ∃ Y : Field 2 → ℝ, Measurable[info U ⊔ info V] Y ∧ X =ᵐ[μ.toMeasure] Y)
    (hX : MemLp X 2 μ.toMeasure) {ε : ℝ} (hε : 0 < ε) :
    ∃ j, ∃ u : Row j × Row j → ℝ,
      (∫ ω, (X ω - u (pair b c j ω))^2 ∂μ.toMeasure) < ε := by
  obtain ⟨k,hk⟩ := clipped hX hε
  let Y (j : ℕ) := μ.toMeasure[X | joint b c j]
  let W (j : ℕ) (ω : Field 2) := (X ω - clip k (Y j ω)) ^ 2
  have hY (j : ℕ) : Measurable[joint b c j] (Y j) :=
    stronglyMeasurable_condExp.measurable
  have hw (j) : AEStronglyMeasurable (W j) μ.toMeasure :=
    (continuous_id.pow 2).comp_aestronglyMeasurable
      (hX.aestronglyMeasurable.sub (((continuous_clip k).measurable.comp
        ((hY j).mono ((joint b c).le _) le_rfl)).aestronglyMeasurable))
  have ht : Tendsto (fun j => ∫ ω, W j ω ∂μ.toMeasure) atTop
      (𝓝 (∫ ω, (X ω - clip k (X ω))^2 ∂μ.toMeasure)) := by
    refine tendsto_integral_of_dominated_convergence
      (fun ω => 2 * (X ω ^ 2 + (k:ℝ)^2)) hw
      ((hX.integrable_sq.add (integrable_const _)).const_mul 2)
      (fun j => .of_forall fun ω => bound (z := (k:ℝ)) _ (by
        rw [abs_of_nonneg (Nat.cast_nonneg k : (0:ℝ) ≤ k)]
        exact abs_clip (Nat.cast_nonneg k) _)) ?_
    filter_upwards [converges hb hc hm hX] with ω hω
    exact (tendsto_const_nhds.sub (((continuous_clip k).tendsto _).comp hω)).pow 2
  obtain ⟨j,hj⟩ := (ht.eventually_lt_const hk).exists
  obtain ⟨u,_,hu⟩ := (show Measurable[MeasurableSpace.comap (pair b c j) inferInstance]
    (Y j) from hY j).exists_eq_measurable_comp
  refine ⟨j, clip k ∘ u, ?_⟩
  unfold W at hj
  rw [hu] at hj
  exact hj

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Union.Extend
end
