module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face.Reflection
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face.Limit

/-! Transfer to the same free state at the susceptibility threshold.
The finite observation set and the signal positions stay fixed throughout
the volume limit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face

open Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)}
  {ι : Type*} {l : Filter ι} {Ω : ι → Finset Site}

theorem tendsto_overlap_at_chi (hν : IsFreeBoundaryState betaChi ν)
    (hΩ : ∀ T : Finset Site, ∀ᶠ n in l, T ⊆ Ω n) (S : Finset Site)
    (i : Fin 2) (x y : Site) :
    Tendsto (fun n => overlap (XY.freeLaw betaChi (Ω n)) S i x y) l
      (𝓝 (overlap ν S i x y)) := by
  rw [free_unique hν NonGaussian.Threshold.free_at_chi]
  exact tendsto_overlap NonGaussian.Threshold.betaChi_pos.le hΩ S i x y

theorem eventually_prediction_sq_le (hν : IsFreeBoundaryState betaChi ν)
    (hΩ : ∀ T : Finset Site, ∀ᶠ n in l, T ⊆ Ω n)
    {S : Finset Site} {k : Fin 3} {t : ℤ} (hS : ∀ y ∈ S, y k = t)
    (i : Fin 2) (x : Site) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in l, (∫ σ, (prediction (XY.freeLaw betaChi (Ω n)) S i x σ)^2
        ∂(XY.freeLaw betaChi (Ω n)).toMeasure) ≤
      spinTwoPoint ν (axisReflection k (2*t) x - x) / 2 + ε := by
  have h := (overlap_self_le hν hS i x).trans_lt (lt_add_of_pos_right _ hε)
  filter_upwards [(tendsto_overlap_at_chi hν hΩ S i x x).eventually (gt_mem_nhds h)] with n hn
  rw [← overlap_self]
  exact hn.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Face
end
