module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Columns
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Recover every fixed reflected pairing by the same finite-rank
approximants. The dominating function is taken at one lattice and
depends on its square, but is independent of the approximant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive

open Filter MeasureTheory StatisticalMechanics PhaseDiagram
open Function
open scoped Classical

open FixedCenter.Large.Projection (lift inner_lift)
open NonGaussian (betaChi)
open Wall (Observable predict vacuum)
open Mixing (reflection)
open QFTInfra.Lattice.MaximalCorrelation (axisReflection)
open scoped InnerProductSpace Topology

namespace Square

variable {h : ℕ}

def envelope (h : ℕ) (M : ℝ) : Observable :=
  ⟨fun σ => M * ‖lift (column h σ)‖ * ‖lift (row h σ)‖ / mass h σ,
    ((continuous_const.mul (lift.continuous.comp (column h).continuous).norm).mul
      (lift.continuous.comp (row h).continuous).norm).div (mass h).continuous
        (fun σ => (mass_pos h σ).ne')⟩

theorem wall_le {T : Map h} {M : ℝ} (hm : ‖T‖ ≤ M) (σ : SpinConfiguration 2) :
    ‖wall T σ‖ ≤ envelope h M σ := by
  change ‖⟪T (lift (column h σ)),lift (row h σ)⟫_ℝ / mass h σ‖ ≤ _
  rw [norm_div,Real.norm_of_nonneg (mass_pos h σ).le,Real.norm_eq_abs]
  exact div_le_div_of_nonneg_right
    ((abs_real_inner_le_norm ..).trans
      (mul_le_mul_of_nonneg_right (T.le_of_opNorm_le hm _) (norm_nonneg _)))
    (mass_pos _ _).le

theorem tends {T : Map h} {U : ℕ → Map h} (hb : ∀ n, ‖U n‖ ≤ ‖T‖)
    (ht : ∀ v, Tendsto (fun n => U n v) atTop (𝓝 (T v))) (p : ℕ) :
    Tendsto (fun n => reflection (wall (U n)) (wall (U n)) p) atTop
      (𝓝 (reflection (wall T) (wall T) p)) := by
  let r := axisReflection 2 (2*p)
  let H := envelope h ‖T‖
  have hr : Continuous (fun σ : SpinConfiguration 2 => σ ∘ r) :=
    continuous_pi fun _ => continuous_apply _
  have hp (σ : SpinConfiguration 2) :
      Tendsto (fun n => wall (U n) σ) atTop (𝓝 (wall T σ)) :=
    ((ht (lift (column h σ))).inner tendsto_const_nhds).div_const _
  refine tendsto_integral_of_dominated_convergence (fun σ => H σ * H (σ ∘ r))
    (fun n => ((wall (U n)).continuous.fun_mul
      ((wall (U n)).continuous.comp hr)).aestronglyMeasurable)
    ((H.continuous.fun_mul (H.continuous.comp hr)).integrable_of_hasCompactSupport
      (.of_compactSpace _)) ?_ ?_
  · intro n
    refine .of_forall fun σ => ?_
    change ‖wall (U n) σ * wall (U n) (σ ∘ r)‖ ≤ _
    rw [norm_mul]
    exact mul_le_mul (wall_le (hb n) _) (wall_le (hb n) _) (norm_nonneg _)
      ((norm_nonneg _).trans (wall_le (hb n) _))
  · exact .of_forall fun σ => (hp σ).mul (hp (σ ∘ r))

/-- A single kernel meets the prescribed accuracy on the incoming and
outgoing vectors, as well as on all the listed reflection distances. -/
theorem finite {T : Map h} (hT : Preserves T) (hh : 1 ≤ h)
    (V : Finset (Space h)) (s : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ (K : Kernel ↥(square h)) (U : Map h), FiniteRank K ∧ Implements K U ∧
      ‖U‖ ≤ ‖T‖ ∧ K.Bound ‖T‖ ∧
      (∀ v ∈ V, dist (U v) (T v) < ε ∧
        dist (ContinuousLinearMap.adjoint U v) (ContinuousLinearMap.adjoint T v) < ε) ∧
      ∀ k ≤ s, dist (reflection (read h K) (read h K) (Mixing.distance (2*h) k))
        (reflection (wall T) (wall T) (Mixing.distance (2*h) k)) < ε := by
  obtain ⟨K,U,htbl,hu,hv⟩ := realize hT
  have vectors := (eventually_all_finite V.finite_toSet).mpr
    (fun v _ => (Metric.tendsto_nhds.mp (hu v) _ hε).and (Metric.tendsto_nhds.mp (hv v) _ hε))
  have pairs := (eventually_all_finite (Set.finite_Iic s)).mpr fun k _ =>
    Metric.tendsto_nhds.mp (tends (fun n => (htbl n).2.2.1) hu (Mixing.distance (2*h) k)) _ hε
  obtain ⟨n,hn,hp⟩ := (vectors.and pairs).exists
  obtain ⟨hf,hi,hm,hb⟩ := htbl n
  refine ⟨K n,U n,hf,hi,hm,hb,hn,fun k hk => ?_⟩
  have hdist : 2*h < Mixing.distance (2*h) k := by
    have := Mixing.distance_le (2*h) k
    omega
  rw [raw_eq hi hh hdist]
  exact hp k hk

end Square

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive
end
