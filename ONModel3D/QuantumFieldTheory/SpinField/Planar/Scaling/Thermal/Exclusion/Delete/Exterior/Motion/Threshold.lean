module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Mixing.Grid

/-! The first dyadic measurement can be chosen uniformly in the probe,
physical test and microscopic scales. The size of the fixed shell, its
geometric packing and the cost per stress point determine this choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion

open MeasureTheory Filter StatisticalMechanics PhaseDiagram
open Stress.Fixed (Observable IsBoundedObservable prediction)
open Wall (vacuum)
open NonGaussian (betaChi)
open scoped Topology

open Selection.Threshold (Fiber)
open Detection.Mixing (borel Priced Tested)
open Detection.Positive.Cross (Frame)
open Stress.Fixed.Gap.Compact (ProductControl)
open ContinuousLinearMap (adjoint)
open scoped InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] {ν : Measure E}
    {ι : Type*} {l : Filter ι} {P : Fiber} [CompleteSpace P.E]
    {r p : ι → ℕ} {C : Frame P l} {T : P.E →L[ℝ] P.E}
    {η : Type*} [Fintype η] {c δ M L : ℝ}
open Detection.Mixing (factor factor_pos)
open Stress.Fixed.Construction.WallGate (cost_inner)
open Stress.Fixed.Gap.Compact (productControl)
open Module

theorem threshold [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    {μ : Measure E} [μ.IsAddHaarMeasure] [IsFiniteMeasure ν]
    (η : Type*) [Fintype η] (C : Frame P l) (ht : Current.BoundedTwist)
    (hd : finrank ℝ E = 3) (hν : ν ≤ μ) (hc : 0 < c) (hu : c ≤ 1)
    (hm : 0 ≤ M) (hL : 0 ≤ L) :
    ∃ A > (0:ℝ), ∀ᶠ J in (atTop : Filter ℕ), 3 ≤ J ∧
      ∀ ⦃T : P.E →L[ℝ] P.E⦄ ⦃r p : ι → ℕ⦄,
        Moves η ν C T r p c (L / factor J) M → Tested C T r p A := by
  obtain ⟨B,K,hg⟩ := Packing.geometry hd hν hc hu
  obtain ⟨D,hD,hd⟩ := cost_inner ht
  obtain ⟨F,hF,hf⟩ := productControl NonGaussian.Threshold.free_at_chi ht
  refine ⟨2*D^2,by positivity,?_⟩
  have hpow : Tendsto (fun J : ℕ => (2:ℝ)^J) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [eventually_ge_atTop 3,hpow.eventually
    (eventually_ge_atTop (L * (max F D * M) * Packing.rate c B K))] with J hj hb
  refine ⟨hj,fun T r p h => h.tested hf hF hd hD hg hm (div_nonneg hL
    (factor_pos J).le) ?_⟩
  rw [div_mul_eq_mul_div,div_mul_eq_mul_div,div_le_iff₀ (factor_pos J)]
  exact hb.trans_eq (by unfold factor; ring)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion
