module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single.Prediction
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Trim.Step

/-! A common clipping threshold preserves the two signed colour
symmetries. Clipping the conditional mean minimizes its prediction
error among all insertions with that uniform bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single

open MeasureTheory StatisticalMechanics PhaseDiagram
open Stress.Fixed Stress.Fixed.Construction
open NonGaussian (betaChi)
open Recovery.Layer.Match (Colors VectorTest)

variable {l r : ℕ} {M : ℝ} {F G : Observable} {X Y : Fin 2 → Observable}

theorem sub_colors (hx : Colors X) (hy : Colors Y) : Colors (X-Y) where
  flip i j σ := by
    simp only [Pi.sub_apply,hx.flip,hy.flip]
    split <;> ring
  swap i j σ := by simp only [Pi.sub_apply,hx.swap,hy.swap]

def clipped (r : ℕ) (M : ℝ) (F : Observable) : Observable :=
  fun σ => Trim.clip M (gibbsAverage (box (r-1)) F σ)

theorem clipped_wall (hr : 1 ≤ r) (hf : IsBoundedObservable F)
    (hs : DependsOn F (box r : Set Site)) :
    DependsOn (clipped r M F) (cubeWall r : Set Site) :=
  fun _ _ h => congrArg (Trim.clip M) (wall_dependsOn hr hf.1 hs h)

theorem clipped_local (hr : l < r) (hM : 0 ≤ M)
    (hx : Colors X) (hf : ∀ i, IsBoundedObservable (X i))
    (hs : ∀ i, DependsOn (X i) (box l : Set Site)) :
    VectorTest (box r) (fun i => clipped r M (X i)) := by
  have hw := colors_wall hx hf betaChi (box (r-1))
  refine ⟨⟨?_,?_⟩,fun i => ?_,fun i => ?_⟩
  · intro i j σ
    have he := hw.flip i j σ
    unfold clipped
    change gibbsAverage _ (X j) _ = if i = j then -_ else _ at he
    rw [he]
    split
    · exact Trim.clip_neg hM _
    · rfl
  · intro i j σ
    exact congrArg (Trim.clip M) (hw.swap i j σ)
  · exact continuous_const.min (continuous_const.max (continuous_gibbsAverage (hf i)
      ((hs i).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset (by omega))))))
  · exact (clipped_wall (by omega) (hf i)
      ((hs i).mono (Finset.coe_subset.mpr (Critical.Cut.box_subset hr.le)))).mono
        (Finset.coe_subset.mpr Finset.sdiff_subset)

theorem clipped_best {x y : ℝ} (hy : |y| ≤ M) :
    |x - Trim.clip M x| ≤ |x-y| := by
  rw [Trim.clip_error ((abs_nonneg _).trans hy)]
  unfold Trim.excess
  split
  · rw [mul_one,mul_one]
    exact (sub_le_sub_left hy _).trans ((le_abs_self _).trans (abs_abs_sub_abs_le _ _))
  · simp

theorem clipped_compare (hr : 1 ≤ r) (hf : IsBoundedObservable F)
    (hs : DependsOn F (box r : Set Site)) (hg : IsBoundedObservable G)
    (hb : ∀ σ, |G σ| ≤ M) (hM : 0 ≤ M) :
    prediction (F - clipped r M F) r ≤ prediction (F-G) r := by
  have hz : IsBoundedObservable (clipped r M F) := Trim.bounded_clip hM (hf.gibbsAverage (box (r-1))).1
  rw [Trim.residual hf hz (clipped_wall hr hf hs), prediction_wall (hf.sub hg).1]
  refine integral_mono_of_nonneg (.of_forall fun _ => abs_nonneg _)
    (((hf.sub hg).gibbsAverage _).integrable _).abs (.of_forall fun σ => ?_)
  dsimp only
  unfold gibbsAverage
  rw [integral_sub' (hf.integrable _) (hg.integrable _)]
  apply clipped_best
  refine abs_integral_le_integral_abs.trans ?_
  simpa using integral_mono (hg.integrable (updateLaw betaChi (box (r-1)) σ)).abs
    (integrable_const M) hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Single
end
