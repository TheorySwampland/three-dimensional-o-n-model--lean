module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Tower
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Projection
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Cut.Approximation
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! A signed bounded probe can be replaced, to arbitrary accuracy in
the free prediction, by the difference of two continuous nonnegative
probes on the same box. The two costs depend only on the signed cost. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width

open MeasureTheory Filter Stress.Fixed Stress.Fixed.Construction
open scoped Topology

variable {X Y : Stress.Fixed.Observable} {r : ℕ} {ε U : ℝ}

private theorem subtract_average (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y)
    (B : Finset Site) : gibbsAverage B (X - Y) = gibbsAverage B X - gibbsAverage B Y := by
  funext σ
  exact integral_sub' (hX.integrable _) (hY.integrable _)

private theorem residual (hX : IsBoundedObservable X) (hY : IsBoundedObservable Y) (r : ℕ) :
    prediction (X - Y) r = prediction (gibbsAverage (box (r - 1)) X - Y) r := by
  rw [prediction_wall (hX.sub hY).1, prediction_wall ((hX.gibbsAverage _).sub hY).1,
    subtract_average hX hY, subtract_average (hX.gibbsAverage _) hY,
    gibbsAverage_tower (Finset.Subset.refl _) hX]

private theorem approximate_wall (hr : 0 < r) (hX : IsBoundedObservable X)
    (hd : DependsOn X (box r : Set Site)) (hu : prediction X r ≤ U) (he : 0 < ε) :
    ∃ G : Stress.Fixed.Observable, Continuous G ∧ DependsOn G (box r : Set Site) ∧
      (∫ σ, |G σ| ∂(freeCube r).toMeasure) ≤ U+1 ∧ prediction (X-G) r ≤ ε := by
  let F := gibbsAverage (box (r-1)) X
  have hF : IsBoundedObservable F := hX.gibbsAverage _
  have hs : DependsOn F (box r : Set Site) :=
    (wall_dependsOn hr hX.1 hd).mono (Finset.coe_subset.mpr Finset.sdiff_subset)
  obtain ⟨R,g,hc,hg,hb,ht,_⟩ := WallGate.approx (freeCube r) (freeCube r) hF hs
  have ht₁ : Tendsto (fun n => ∫ σ, |g n σ| ∂(freeCube r).toMeasure) atTop
      (𝓝 (prediction X r)) := by
    rw [prediction_wall hX.1]
    exact tendsto_integral_of_dominated_convergence (fun _ => R)
      (fun n => (hc n).abs.aestronglyMeasurable) (integrable_const _)
      (fun n => .of_forall fun σ => by simpa using hb n σ) (ht.mono fun _ h => h.abs)
  have ht₂ : Tendsto (fun n => ∫ σ, |F σ - g n σ| ∂(freeCube r).toMeasure) atTop (𝓝 0) := by
    obtain ⟨A,hA⟩ := hF.2
    rw [← integral_zero (μ := (freeCube r).toMeasure) (G := ℝ)]
    refine tendsto_integral_of_dominated_convergence (fun _ => A+R)
      (fun n => (hF.1.sub (hc n).measurable).abs.aestronglyMeasurable)
      (integrable_const _) ?_ ?_
    · intro n
      filter_upwards with σ
      rw [Real.norm_eq_abs,abs_abs]
      exact (abs_sub ..).trans (add_le_add (hA _) (hb n _))
    · filter_upwards [ht] with σ hσ
      simpa using ((tendsto_const_nhds (x := F σ)).sub hσ).abs
  obtain ⟨n,hn,hm⟩ := ((ht₁.eventually_le_const (hu.trans_lt (lt_add_one U))).and
    (ht₂.eventually_le_const he)).exists
  refine ⟨g n,hc n,hg n,hn,?_⟩
  have hG := IsBoundedObservable.of_continuous (hc n)
  rw [residual hX hG]
  exact (prediction_le_integral hr (hF.sub hG).1 ((hF.sub hG).integrable _)).trans hm

/-- Two positive readings suffice at the original radius. -/
theorem signed_approximation (hr : 0 < r) (hX : IsBoundedObservable X)
    (hd : DependsOn X (box r : Set Site)) (hu : prediction X r ≤ U) (he : 0 < ε) :
    ∃ Y Z : Thermal.Exclusion.Wall.Observable,
      (DependsOn Y (box r : Set Site) ∧ (∀ σ, 0 ≤ Y σ) ∧ prediction Y r ≤ U+1) ∧
      (DependsOn Z (box r : Set Site) ∧ (∀ σ, 0 ≤ Z σ) ∧ prediction Z r ≤ U+1) ∧
      prediction (X - (⇑Y - ⇑Z)) r ≤ ε := by
  obtain ⟨G,hc,hg,hp,hm⟩ := approximate_wall hr hX hd hu he
  let Y : Thermal.Exclusion.Wall.Observable := ⟨fun σ => max (G σ) 0, hc.max continuous_const⟩
  let Z : Thermal.Exclusion.Wall.Observable := ⟨fun σ => max (-G σ) 0, hc.neg.max continuous_const⟩
  have bound (W : Thermal.Exclusion.Wall.Observable) (hw : ∀ σ, 0 ≤ W σ)
      (hle : ∀ σ, W σ ≤ |G σ|) : prediction W r ≤ U+1 := by
    have hW := IsBoundedObservable.of_continuous W.continuous
    refine (prediction_le_integral hr hW.1 (hW.integrable _)).trans ((integral_mono
      (hW.integrable _).abs ((IsBoundedObservable.of_continuous hc).integrable _).abs
      (fun σ => ?_)).trans hp)
    exact (abs_of_nonneg (hw σ)).trans_le (hle σ)
  have hv : ⇑Y - ⇑Z = G := by
    funext σ
    change max (G σ) 0 - max (-G σ) 0 = G σ
    rcases le_total 0 (G σ) with h | h
    · rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]
    rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),zero_sub,neg_neg]
  refine ⟨Y,Z,⟨fun _ _ h => congrArg (fun x : ℝ => max x 0) (hg h),
    fun _ => le_max_right _ _,bound Y (fun _ => le_max_right _ _) fun _ =>
      max_le (le_abs_self _) (abs_nonneg _)⟩,⟨fun _ _ h =>
        congrArg (fun x : ℝ => max (-x) 0) (hg h),fun _ => le_max_right _ _,
          bound Z (fun _ => le_max_right _ _) fun _ =>
            max_le (neg_le_abs _) (abs_nonneg _)⟩,by rwa [hv]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Peak.Wall.Width
