module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour.Joint
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Fourth.Tail.FK.Planar

/-! After summing the multiplicities the remaining edge record
has the law of the FK trials for a single planar coordinate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour

open NonGaussian.Bridge (vacuum)
open Stress.Fixed.Gap.Arm.Tail
open Critical.AxialComparison MeasureTheory StatisticalMechanics.PhaseDiagram Classical

variable {I E : Type} [Fintype E] (g : NonGaussian.Bridge.Graph I E) (q : I → ℝ) (c : Fin 2)

theorem result_mask (b : E → Bool) (η : I → Spin 2) :
    result g q (mask c b) η = planarWeight g.left g.right (g.weaken q) (planarCoords η) *
      ∏ e, FK.chance (g.weaken q e) ((η (g.left e)).val c) ((η (g.right e)).val c) (b e) := by
  let p := fun e => FK.chance (g.weaken q e) ((η (g.left e)).val c) ((η (g.right e)).val c) (b e)
  have h (i : Fin 2) (e : E) :
      value (mask c b i e) (argument g q η i e) =
      value (blank E i e) (argument g q η i e) * (if i = c then p e else 1) := by
    by_cases hi : i = c
    · subst i
      rw [mask,ite_eq_left rfl,ite_eq_left rfl,argument,value_edge _ _ _ _ (g.weaken_nonneg q e)]
      rfl
    · simp [mask,blank,hi]
  rw [← result_blank]
  simp only [result,h,Finset.prod_mul_distrib]
  fin_cases c <;> simp [Fin.prod_univ_two,p]

theorem result_trial (P : (E → Bool) → Prop) (η : I → Spin 2) :
    (∑ b ∈ Finset.univ.filter P, result g q (mask c b) η) =
      planarWeight g.left g.right (g.weaken q) (planarCoords η) *
        FK.trial g.left g.right (g.weaken q) P (fun i => (η i).val c) := by
  simp only [result_mask,FK.trial,← Finset.sum_filter,Finset.mul_sum]

theorem continuous_result_mask (b : E → Bool) : Continuous (result g q (mask c b)) := by
  have hh (η : I → Spin 2) : result g q (mask c b) η =
      planarWeight g.left g.right (g.weaken q) (planarCoords η) *
        FK.trial g.left g.right (g.weaken q) (fun d => d = b) (fun i => (η i).val c) := by
    have hs (P : (E → Bool) → Prop) (hp : ∀ d, P d ↔ d = b) :
        Finset.univ.filter P = {b} := by
      ext d
      simp only [Finset.mem_filter,Finset.mem_univ,true_and,hp,Finset.mem_singleton]
    rw [← result_trial,hs _ (fun _ => Iff.rfl),Finset.sum_singleton]
  have hc : Continuous fun η : I → Spin 2 => fun i => (η i).val c := by
    have hh' (i : I) (k : Fin (2 : ℕ+)) : Continuous fun η : I → Spin 2 => (η i).val k :=
      (EuclideanSpace.proj k).continuous.comp (continuous_subtypeVal.comp (continuous_apply i))
    exact continuous_pi fun i => hh' i c
  have hw : Continuous (planarWeight g.left g.right (g.weaken q)) := by
    unfold planarWeight
    fun_prop
  rw [funext hh]
  exact (hw.comp continuous_planarCoords).mul ((FK.trial_continuous _ _ _ _).comp hc)

variable [Fintype I] [DecidableEq I]

theorem total_record (P : (E → Bool) → Prop) :
    FK.total g.left g.right (g.weaken q) P =
      signCount I * ∑ b ∈ Finset.univ.filter P, ∫ η, result g q (mask c b) η ∂spinProduct 2 I := by
  have hi (b) : Integrable (result g q (mask c b)) (spinProduct 2 I) :=
    (continuous_result_mask g q c b).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [FK.total_eq,← FK.trial_coordinate _ _ _ _ c,← integral_finsetSum _ (fun b _ => hi b)]
  simp only [result_trial]

theorem total_all :
    FK.total g.left g.right (g.weaken q) (fun _ => True) = signCount I * vacuum g q := by
  have hh (a : I → ℝ) : FK.trial g.left g.right (g.weaken q) (fun _ => True) a = 1 := by
    simp only [FK.trial,ite_true]
    rw [FK.sum_choice (fun e => FK.chance (g.weaken q e) (a (g.left e)) (a (g.right e)))]
    simp only [FK.chance_sum,Finset.prod_const_one]
  simp only [FK.total_eq,hh,mul_one,integral_planarWeight]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Protection.Colour
end
