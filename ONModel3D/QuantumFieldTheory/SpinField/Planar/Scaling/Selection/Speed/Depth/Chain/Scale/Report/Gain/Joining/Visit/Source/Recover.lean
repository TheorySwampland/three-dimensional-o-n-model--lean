module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Expansion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Visit.Source.Exchange
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Transformation.Component

/-! Recover the compact vector moments on overlapping supports from the diagonal exponential source. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment

open MeasureTheory Filter QFTInfra.Foundation
open Critical (RealTest componentTest)
open Critical.Interaction (Kernel)
open scoped Topology Classical

variable {K : Kernel 2} {μ : FieldLaw 2} {n : ℕ}

open Critical (projectTest project_component projectTest_apply)

theorem recover (hg : Reference.Generates (Reference.line (generate K)) μ)
    (hs : Exchangeable K) (f : Fin n → SpinTest 2)
    (hi : ∀ a : Fin n → Fin n, ∀ c, Integrable (density K (f ∘ a) c)) :
    mixedMoment μ f = mixed K f := by
  refine polarize (X := fun a => mixedMoment μ (f ∘ a)) (Y := fun a => mixed K (f ∘ a))
    (field_permute μ f) (mixed_permute hs f) ?_
  intro e
  exact (power_contrast hg f e).symm.trans ((power hg _ n).trans (diagonal_contrast f e hi))

theorem scalar_mixed (K : Kernel 2) (l : Fin n → Fin 2) (f : Fin n → RealTest) :
    mixed K (fun i => componentTest (N := 2) (l i) (f i)) =
      ∫ x : Config 2 n, K n l x * ∏ i, f i (x i) := by
  unfold mixed
  rw [Finset.sum_eq_single l]
  · refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    refine congrArg (K n l x * ·) (Finset.prod_congr rfl fun i _ => ?_)
    change projectTest (N := 2) (l i) (componentTest (N := 2) (l i) (f i)) (x i) = _
    exact congrArg (fun u : RealTest => u (x i))
      ((project_component (N := 2) (l i) (l i) (f i)).trans (ite_eq_left rfl))
  · intro c _ h
    obtain ⟨i,hi⟩ := Function.ne_iff.mp h
    have hz (x : Config 2 n) :
        density K (fun i => componentTest (N := 2) (l i) (f i)) c x = 0 := by
      unfold density
      refine mul_eq_zero_of_right _ ?_
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      change projectTest (N := 2) (c i) (componentTest (N := 2) (l i) (f i)) (x i) = 0
      exact congrArg (fun u : RealTest => u (x i))
        ((project_component (N := 2) (c i) (l i) (f i)).trans (ite_eq_right hi))
    simp [hz]
  exact fun h => (h (Finset.mem_univ l)).elim

set_option maxHeartbeats 800000 in
theorem represents (hg : Reference.Generates (Reference.line (generate K)) μ)
    (hs : Exchangeable K)
    (hi : ∀ m (c : Fin m → Fin 2) (f : Fin m → RealTest), (∀ i, HasCompactSupport ⇑(f i)) →
      Integrable (fun x : Config 2 m => K m c x * ∏ i, f i (x i))) :
    RepresentsCompactMoments μ K := by
  intro n l f hf
  refine ⟨hi n l f hf,?_⟩
  rw [← scalar_mixed]
  apply recover hg hs
  intro a c
  refine hi n c (fun i => projectTest (N := 2) (c i) (componentTest (N := 2) (l (a i)) (f (a i)))) ?_
  intro i
  apply (congrArg (fun u : RealTest => HasCompactSupport ⇑u)
    (project_component (N := 2) (c i) (l (a i)) (f (a i)))).mpr
  split
  · exact hf _
  exact HasCompactSupport.zero

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Moment
end
