module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum.Order
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Relative.Finite.Flow

/-! The physical line and the complete bridge have the same terminal
reading after division by the initial partition function. The proof uses
the first-jump identity on the entire cube of residual radii. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum

open MeasureTheory NonGaussian Bridge StatisticalMechanics
open Susceptibility.Average Trail
open scoped ENNReal

variable {V E : Type} [DecidableEq V] [Fintype V] [Fintype E]
    (g : Bridge.Graph V E) (R : Rotor V E) {F : Weight V}

omit [DecidableEq V] in
/-- The extra spin is isolated after deleting all field edges. -/
theorem partition_base (q : V → ℝ) : (erase R).Z q = vacuum R.base q := by
  rw [Rotor.Z,Rotor.vacuum_relative,vacuum,PhaseDiagram.XY.partition,PhaseDiagram.XY.partition]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
  simp only [PhaseDiagram.XY.angleWeight,Fintype.sum_sum_type,Rotor.rate,Rotor.weaken,
    erase,Sum.elim_inl,Sum.elim_inr,Pi.zero_apply,zero_mul,Finset.sum_const_zero,
    add_zero]
  rfl

private theorem equation (i b : V) (F : Weight V) {q : V → ℝ} (hq : 0 ≤ q) (hu : q ≤ 1) :
    lift (line g i b F) q =
      (∫ t in (0:ℝ)..q i, Walk.stop b (lift F) i (Function.update q i t)) +
      ∑ j, g.jump i j * ∫ t in (0:ℝ)..q i, lift (line g j b F) (Function.update q i t) := by
  rw [lift_apply _ hq hu,line,route_eq]
  simp only [ContinuousMap.add_apply,ContinuousMap.smul_apply,ContinuousMap.sum_apply,
    smul_eq_mul]
  by_cases hi : i = b
  · subst i
    simp only [Walk.stop,ite_true,Pi.single_eq_same,one_mul]
    rfl
  simp only [Walk.stop,ite_eq_right hi,Pi.single_eq_of_ne hi,zero_mul,
    intervalIntegral.integral_zero]
  rfl

theorem integral_line (x y : V) (q : Radius V) {T : (V → ℝ) → ℝ}
    (he : ∀ r : Radius V, T r.val = F r) (hF : 0 ≤ F) :
    (∫⁻ h, ENNReal.ofReal (T (h 0)) ∂Walk.paths g x y (initial q.val)) =
      ENNReal.ofReal (line g x y F q) := by
  have hc : Continuous (lift F) := (lift F).continuous
  have hm : (∫⁻ h, ENNReal.ofReal (T (h 0)) ∂Walk.paths g x y (initial q.val)) =
      ∫⁻ h, ENNReal.ofReal (lift F (h 0)) ∂Walk.paths g x y (initial q.val) := by
    apply lintegral_congr_ae
    filter_upwards [Walk.paths_bound g x y (h := initial q.val) q.property.1] with u hu
    rw [lift_apply _ hu.1 (hu.2.trans q.property.2)]
    exact congrArg ENNReal.ofReal (he ⟨_,hu.1,hu.2.trans q.property.2⟩)
  rw [hm,Walk.paths_stop _ _ _ _ hc,
    Walk.integral_eq g (Q := 1) (F := fun j => lift (line g j y F)) (Walk.stop_continuous y hc)
      (fun j => (lift _).continuous) ?_ ?_ (fun j _ => equation g j y F) x
      (initial q.val) q.property.1 q.property.2]
  · exact congrArg ENNReal.ofReal (lift_apply _ q.property.1 q.property.2)
  · intro i r hr hu
    unfold Walk.stop
    rw [lift_apply _ hr hu]
    exact ite_nonneg (hF _) le_rfl
  intro i r hr hu
  rw [lift_apply _ hr hu]
  exact line_nonneg _ hF _ _ _

theorem read_line (x y : V) (q : Radius V) (hF : 0 ≤ F) :
    line R.base x y (F * partition (erase R)) q / (erase R).Z q.val =
      ∫ h, lift F (h 0) ∂Marked.law R.base q.val x y := by
  rw [partition_base R,Marked.law_read R.base x y (q := q.val) (f := fun h => lift F (h 0))
    ((lift F).continuous.measurable.comp (measurable_pi_apply 0)) (fun h => hF (cap (h 0)))]
  let T := fun r => vacuum R.base r * lift F r
  have he (r : Radius V) : T r.val = (F * partition (erase R)) r := by
    rw [ContinuousMap.mul_apply,partition_apply,partition_base]
    exact (congrArg (_ * ·) (lift_apply F r.property.1 r.property.2)).trans (mul_comm ..)
  have hp := mul_nonneg hF (partition_nonneg (erase R))
  rw [integral_line R.base x y q (T := T) he hp,
    ENNReal.toReal_ofReal (show 0 ≤ line R.base x y (F * partition (erase R)) q from
      line_nonneg _ hp x y q)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Time.Vacuum
