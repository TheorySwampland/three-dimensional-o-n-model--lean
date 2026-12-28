module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Update
import ONModel3D.QuantumFieldTheory.SpinField.Critical.Activation.Geometry
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Regularize

/-!
# Projecting the inner deletion onto the same middle wall

The projected weight is a single positive continuous function for the
finite free cube and the thermodynamic limit. Only its normalization
can depend on the exterior volume.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap

open Construction StatisticalMechanics NonGaussian MeasureTheory Filter
open scoped Topology

namespace Fourth

open Report WallGate.Angle

variable {ν q : ProbabilityMeasure (SpinConfiguration 2)} {t s n : ℕ}
    {φ : ℕ → ℕ} {X : Observable}

def mass (t : ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2)) :=
  ∫ σ, holeWeight (box (4 * t)) σ ∂ν.toMeasure

def middle (t s : ℕ) : Observable :=
  gibbsAverage (box (s - 1)) (holeWeight (box (4 * t)))

theorem mass_pos (t : ℕ) (ν : ProbabilityMeasure (SpinConfiguration 2)) : 0 < mass t ν :=
  integral_holeWeight_pos _ _

theorem middle_pos (t s : ℕ) (σ : SpinConfiguration 2) : 0 < middle t s σ :=
  integral_holeWeight_pos _ (updateLaw betaChi (box (s - 1)) σ)

theorem middle_continuous (h : 4 * t + 1 < s) : Continuous (middle t s) :=
  Shell.continuous_gibbsAverage (.of_continuous (holeWeight_continuous _))
    ((holeWeight_support _).mono (Finset.coe_subset.mpr
      ((Critical.Activation.neighborhood_box _).trans (box_le_box (by omega)))))

theorem middle_support (h : 4 * t + 1 < s) : DependsOn (middle t s) (cubeWall s : Set Site) :=
  wall_dependsOn (by omega) (holeWeight_continuous _).measurable
    ((holeWeight_support _).mono (Finset.coe_subset.mpr
      ((Critical.Activation.neighborhood_box _).trans (box_le_box (by omega)))))

theorem middle_finite (h : 4 * t + 1 < s) (hn : s < n)
    (hx : IsBoundedObservable X) (hs : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, X σ * middle t s σ ∂(freeLaw (box n)).toMeasure) =
      mass t (freeLaw (box n)) * ∫ σ, X σ ∂(punctured t n).toMeasure := by
  have h₁ : neighborhood (box (4 * t)) ⊆ box n :=
    (Critical.Activation.neighborhood_box _).trans (box_le_box (by omega))
  have h₂ : neighborhood (box (s - 1)) ⊆ box n :=
    (Critical.Activation.neighborhood_box _).trans (box_le_box (by omega))
  have he := integral_holeWeight h₁ hx
    (hs.mono (Finset.coe_subset.mpr ((Arm.window_wall (by omega)).trans (Arm.window_mono t hn.le))))
  have hf := integral_free_update h₂ (.of_continuous (holeWeight_continuous (box (4 * t)))) hx
    (hs.mono fun _ hi => (Finset.mem_sdiff.mp hi).2)
  simp only [mul_comm (X _)] at he ⊢
  exact hf.symm.trans he

theorem tendsto_free (hν : IsFreeBoundaryState betaChi ν)
    (hx : IsBoundedObservable X) (hs : DependsOn X (cubeWall s : Set Site)) :
    Tendsto (fun j => ∫ σ, X σ ∂(freeLaw (box j)).toMeasure)
      atTop (𝓝 (∫ σ, X σ ∂ν.toMeasure)) := by
  have hν' := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  obtain ⟨B, hb⟩ := hx.2
  have hb' (η) : ‖pull (cubeWall s) X η‖ ≤ B := (Real.norm_eq_abs _).le.trans (hb _)
  simpa only [pull_eq hs, Report.freeLaw] using
    tendsto_volume_window tendsto_const_nhds eventually_subset_box hν' (measurable_pull hx.1) hb'

theorem middle_limit (hν : IsFreeBoundaryState betaChi ν)
    (h : 4 * t + 1 < s) (hφ : StrictMono φ)
    (hq : Tendsto (fun j => punctured t (φ j)) atTop (𝓝 q))
    (hx : IsBoundedObservable X) (hs : DependsOn X (cubeWall s : Set Site)) :
    (∫ σ, X σ * middle t s σ ∂ν.toMeasure) =
      mass t ν * ∫ σ, X σ ∂q.toMeasure := by
  have hm := tendsto_free hν (hx.mul (.of_continuous (middle_continuous h)))
    (fun _ _ e => congrArg₂ (· * ·) (hs e) (middle_support h e))
  have hν' := (isFreeBoundaryState_iff_tendsto _ _ (fun _ => exterior 0)).mp hν
  let f : C(SpinConfiguration 2, ℝ) := ⟨_, holeWeight_continuous (box (4 * t))⟩
  have ht := ((ProbabilityMeasure.continuous_integral_continuousMap f).tendsto ν).comp hν'
  refine tendsto_nhds_unique ((hm.comp hφ.tendsto_atTop).congr' ?_)
    ((ht.comp hφ.tendsto_atTop).mul (tendsto_wall h hφ hq hx hs))
  filter_upwards [hφ.tendsto_atTop.eventually (eventually_gt_atTop s)] with j hj
  exact middle_finite h hj hx hs

end Fourth

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap
end
