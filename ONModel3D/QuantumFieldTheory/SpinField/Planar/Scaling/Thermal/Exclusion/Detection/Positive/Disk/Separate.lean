module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Exterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Replica.Reflect.Product.Dense

/-! Continuous functions of the plane are determined by products of
an exterior multiplier and a continuous function of the square. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

private abbrev X := SpinConfiguration 2

private def fixed : X := Classical.choice (nonempty_of_isProbabilityMeasure vacuum)

private def off (h : ℕ) : C(X,X) :=
  ⟨fun σ x => if x ∈ exterior h then σ x else fixed x,by
    refine continuous_pi fun x => ?_
    by_cases he : x ∈ exterior h
    · simp only [ite_eq_left he]
      exact continuous_apply x
    simp only [ite_eq_right he]
    exact continuous_const⟩

private def inside (h : ℕ) : C(Config (Patch h),X) :=
  ⟨fillRegion (square h) fixed,continuous_fill _ _⟩

private def pair (h : ℕ) : C(X,X × X) :=
  ⟨fun σ => (off h σ,inside h (coord h σ)),
    (off h).continuous.prodMk ((inside h).continuous.comp (coord h).continuous)⟩

private def weave (h : ℕ) : C(X × X,X) :=
  ⟨fun z => fillRegion (square h) z.1 (coord h z.2),
    (continuous_fillRegion (square h)).comp
      (continuous_fst.prodMk ((coord h).continuous.comp continuous_snd))⟩

private theorem recover (F : Observable) (hd : DependsOn F (plane 0)) :
    (F.comp (weave h)).comp (pair h) = F := by
  refine ContinuousMap.ext fun σ => hd fun x hx => ?_
  change fillRegion (square h) (off h σ) (coord h (inside h (coord h σ))) x = σ x
  by_cases hm : x ∈ square h
  · rw [fillRegion,dite_eq_left hm]
    change fillRegion (square h) fixed (coord h σ) x = σ x
    rw [fillRegion,dite_eq_left hm]
    rfl
  rw [fillRegion,dite_eq_right hm]
  exact ite_eq_left (show x ∈ exterior h from ⟨hx,hm⟩)

private def restrict (h : ℕ) (f : Observable) : Exterior h :=
  ⟨f.comp (off h),by
    intro σ τ he
    refine congrArg f (funext fun x => ?_)
    by_cases hm : x ∈ exterior h
    · simp only [off,ContinuousMap.coe_mk,ite_eq_left hm,he _ hm]
    simp only [off,ContinuousMap.coe_mk,ite_eq_right hm]⟩

theorem separates (L : Observable →L[ℝ] ℝ)
    (hz : ∀ U : Exterior h, ∀ f : Test (Patch h), L (product U f) = 0)
    (F : Observable) (hd : DependsOn F (plane 0)) : L F = 0 := by
  let Q : C(X × X,ℝ) → ℝ := fun A => -|L (A.comp (pair h))|
  have hc : Continuous Q :=
    (L.continuous.comp (ContinuousMap.compCLM ℝ ℝ (pair h)).continuous).abs.neg
  suffices 0 ≤ Q (F.comp (weave h)) by
    unfold Q at this
    rw [recover F hd] at this
    exact abs_nonpos_iff.mp (neg_nonneg.mp this)
  refine Collision.Replica.Reflect.Product.extend Q hc ?_ _
  intro I _ f g A ha
  have he : A.comp (pair h) = ∑ i, product (restrict h (f i)) ((g i).comp (inside h)) := by
    refine ContinuousMap.ext fun σ => ?_
    rw [ContinuousMap.sum_apply,ContinuousMap.comp_apply,ha]
    rfl
  simp only [Q,he,map_sum,hz,Finset.sum_const_zero,abs_zero,neg_zero,le_refl]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
