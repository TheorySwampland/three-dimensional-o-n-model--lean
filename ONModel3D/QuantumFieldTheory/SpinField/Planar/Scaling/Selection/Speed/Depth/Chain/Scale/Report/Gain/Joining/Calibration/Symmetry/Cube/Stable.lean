module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Action

/-! Invariance of the two finite dimensional spans at the unit
sphere implies covariance of the spans at every centre and radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Mark

variable {κ : Type} [Fintype κ]

def Stable (x : κ → Space ℝ) : Prop :=
  ∀ s i, spatial s (x i) ∈ LinearMap.range (fill (J := ℝ) x)

structure Coherent (b : Book κ) : Prop where
  front : Stable (b.front ℝ Frame.unit)
  rear : Stable (b.rear ℝ Frame.unit)

variable {b : Book κ} {x : Sphere → κ → Space ℝ}

theorem Stable.at_sphere (hx : Stable (x Frame.unit))
    (ha : ∀ q i, affine ℝ q (x Frame.unit i) = x q i)
    (s : Spatial) (q : Sphere) (i : κ) :
    spatial s (x q i) ∈ LinearMap.range (fill (J := ℝ) (x (rotate s q))) := by
  obtain ⟨a,he⟩ := hx s i
  refine ⟨a,?_⟩
  rw [← ha q i,spatial_affine,← he,fill_apply,fill_apply,map_sum]
  exact Finset.sum_congr rfl fun j _ => by rw [map_smul,ha]

theorem Coherent.push_front (hc : Coherent b) (s : Spatial) (q : Sphere) (a : κ → ℝ) :
    spatial s (fill (b.front ℝ q) a) ∈
      LinearMap.range (fill (J := ℝ) (b.front ℝ (rotate s q))) := by
  rw [fill_apply,map_sum]
  refine Submodule.sum_mem _ fun i _ => ?_
  rw [map_smul]
  exact Submodule.smul_mem _ _ (hc.front.at_sphere (x := b.front ℝ) (b.affine_front ℝ) s q i)

theorem Coherent.pull_rear (hc : Coherent b) (s : Spatial) (q : Sphere) (j : κ) :
    spatial s⁻¹ (b.rear ℝ (rotate s q) j) ∈
      LinearMap.range (fill (J := ℝ) (b.rear ℝ q)) := by
  have h := hc.rear.at_sphere (x := b.rear ℝ) (b.affine_rear ℝ) s⁻¹ (rotate s q) j
  rwa [show rotate s⁻¹ (rotate s q) = q by simpa using cancel_sphere s⁻¹ q] at h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
