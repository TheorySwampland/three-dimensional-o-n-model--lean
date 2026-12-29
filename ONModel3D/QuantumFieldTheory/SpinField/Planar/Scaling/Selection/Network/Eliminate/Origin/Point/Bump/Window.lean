module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Multiple.Expansion.Window.Approximate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Radial.System
import Mathlib.Tactic.Positivity

/-! One shrinking family of positive unit bumps stays in the separated
punctured ball and converges to the radial point word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Bump

open Critical Filter MeasureTheory Metric QFTInfra.Foundation Stress
open Stress.Insertion.Radial (Good state state_smooth vector vector_eq_state)
open Stress.Multiple.Expansion.Window (Valid bump_valid window)
open Equator.Rigid (normalizedKernel)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (IsUnitBumpAt unitBumpTest isUnitBumpAt_unitBumpTest configBump configBump_support
    configBump_nonneg configBump_mass configBump_integrable)
open scoped Topology

theorem exists_width (w : Stress.Insertion.Radial.Word) :
    ∃ r > (0 : ℝ), ∀ y ∈ closedBall w.point r, Good y :=
  Metric.nhds_basis_closedBall.mem_iff.mp w.good.eventually

def initialWidth (w : Stress.Insertion.Radial.Word) : ℝ := (exists_width w).choose

def width (w : Stress.Insertion.Radial.Word) (n : ℕ) : ℝ :=
  initialWidth w / ((n : ℝ) + 1)

theorem width_pos (w : Stress.Insertion.Radial.Word) (n : ℕ) : 0 < width w n :=
  div_pos (exists_width w).choose_spec.1 (by positivity)

theorem width_limit (w : Stress.Insertion.Radial.Word) : Tendsto (width w) atTop (𝓝 0) := by
  change Tendsto (fun n : ℕ => initialWidth w / ((n : ℝ) + 1)) atTop (𝓝 0)
  simpa only [div_eq_mul_inv, one_mul, mul_zero] using
    tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (initialWidth w)

def test (w : Stress.Insertion.Radial.Word) (n : ℕ) (i : Fin w.length) : RealTest :=
  unitBumpTest (w.point i) (width w n) (width_pos w n)

theorem test_unit (w : Stress.Insertion.Radial.Word) (n : ℕ) (i : Fin w.length) :
    IsUnitBumpAt (test w n i) (w.point i) (width w n) :=
  isUnitBumpAt_unitBumpTest _ _ _

theorem test_support (w : Stress.Insertion.Radial.Word) (n : ℕ) (i : Fin w.length) :
    tsupport ⇑(test w n i) ⊆ closedBall (w.point i) (width w n) :=
  closure_minimal (test_unit w n i).support isClosed_closedBall

theorem test_valid (w : Stress.Insertion.Radial.Word) (n : ℕ) : Valid (test w n) := by
  have hw : width w n ≤ initialWidth w :=
    div_le_self (exists_width w).choose_spec.1.le (le_add_of_nonneg_left (Nat.cast_nonneg n))
  exact bump_valid (width_pos w n) fun y hy =>
    (exists_width w).choose_spec.2 y (closedBall_subset_closedBall hw hy)

theorem integral_tendsto {P E : Type*} [PseudoMetricSpace P] [MeasurableSpace P]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    {μ : Measure P} {x : P} {r : ℕ → ℝ} {b : ℕ → P → ℝ} {F : P → E}
    (hr : Tendsto r atTop (𝓝 0)) (hi : ∀ n, Integrable (b n) μ)
    (hm : ∀ n, (∫ y, b n y ∂μ) = 1) (hp : ∀ n y, 0 ≤ b n y)
    (hs : ∀ n, Function.support (b n) ⊆ closedBall x (r n))
    (hF : ContinuousAt F x) (hIF : ∀ n, Integrable (fun y => b n y • F y) μ) :
    Tendsto (fun n => ∫ y, b n y • F y ∂μ) atTop (𝓝 (F x)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hnear := Metric.tendsto_nhds.mp hF (ε / 2) (half_pos hε)
  obtain ⟨d, hd, hbox⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hnear
  filter_upwards [hr.eventually (gt_mem_nhds hd)] with n hn
  have he : (∫ y, b n y • F y ∂μ) - F x = ∫ y, b n y • F y - b n y • F x ∂μ := by
    rw [integral_sub (hIF n) ((hi n).smul_const _), integral_smul_const, hm n, one_smul]
  rw [dist_eq_norm, he]
  have hbound (y : P) : ‖b n y • F y - b n y • F x‖ ≤ b n y * (ε / 2) := by
    by_cases hy : b n y = 0
    · simp [hy]
    rw [← smul_sub, norm_smul, Real.norm_of_nonneg (hp n y), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left
      (hbox (closedBall_subset_closedBall hn.le (hs n (Function.mem_support.mpr hy)))).le (hp n y)
  have hb := norm_integral_le_of_norm_le ((hi n).mul_const (ε / 2)) (.of_forall hbound)
  rw [integral_mul_const, hm n, one_mul] at hb
  exact hb.trans_lt (half_lt_self hε)

theorem window_limit {Q : FieldLaw 2} {Δ : ℝ} (s : Letter.Packet.Field.Radial.System Q Δ)
    (w : Stress.Insertion.Radial.Word) :
    Tendsto (fun n => window (magneticExtension (normalizedKernel Q)) Δ w.label (test w n))
      atTop (𝓝 (vector (magneticExtension (normalizedKernel Q)) Δ w)) := by
  let K := magneticExtension (normalizedKernel Q)
  rw [vector_eq_state]
  exact integral_tendsto (b := fun n => configBump w.point (width w n) (width_pos w n))
    (width_limit w) (fun n => configBump_integrable _ _ _) (fun n => configBump_mass _ _ _)
    (fun n => configBump_nonneg _ _ _) (fun n => configBump_support _ _ _)
    (state_smooth s.geometry.conformal w.label w.good).continuousAt
    (fun n => Stress.Multiple.Expansion.Window.integrable
      (G := K) s.geometry.conformal w.label (test_valid w n))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Point.Bump
end
