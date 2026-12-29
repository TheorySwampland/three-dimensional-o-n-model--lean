module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Sphere.Read
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! The upper hemisphere is a square-integrable random variable read
from the future. Its norm is given by the full kernel integral, with no
remainder supported on the reflecting plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere

open Critical Filter MeasureTheory Set
open Recovery.Plane (future)
open Recovery.Strong.Magnetic (info)
open scoped Topology InnerProductSpace

variable {μ : FieldLaw 2} {c Δ : ℝ}

def half (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) : Lp ℝ 2 μ.toMeasure :=
  limUnder atTop (sample hu)

variable (hu : Stress.UnitCovariance (μ.map fun ω => c • ω) Δ) (hΔ : Δ ∈ Ioo (0:ℝ) (3/2))

include hΔ

theorem sample_limit : Tendsto (sample hu) atTop (𝓝 (half hu)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (sample_cauchy hu hΔ))

theorem half_future : AEStronglyMeasurable[info future] (half hu) μ.toMeasure := by
  refine (isClosed_aestronglyMeasurable (Recovery.Strong.Magnetic.info_le future)).mem_of_tendsto
    (sample_limit hu hΔ) (.of_forall fun n => ?_)
  exact ⟨_, (read_future c Δ n).stronglyMeasurable, sample_ae hu n⟩

theorem half_sq : ‖half hu‖ ^ 2 = variance Δ := by
  rw [← real_inner_self_eq_norm_sq]
  refine tendsto_nhds_unique ((sample_limit hu hΔ).inner (𝕜 := ℝ) (sample_limit hu hΔ)) ?_
  exact (pair_limit hΔ tendsto_id tendsto_id).congr fun n => (sample_inner hu n n).symm

theorem half_ae :
    ∃ j : ℕ → ℕ, StrictMono j ∧
      ∀ᵐ ω ∂μ.toMeasure, Tendsto (fun n => read c Δ (j n) ω) atTop (𝓝 (half hu ω)) := by
  obtain ⟨j,hj,h⟩ := (tendstoInMeasure_of_tendsto_Lp (sample_limit hu hΔ)).exists_seq_tendsto_ae
  refine ⟨j,hj,?_⟩
  filter_upwards [h,ae_all_iff.mpr (sample_ae hu)] with ω hω he
  exact hω.congr fun n => he (j n)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Sphere
end
