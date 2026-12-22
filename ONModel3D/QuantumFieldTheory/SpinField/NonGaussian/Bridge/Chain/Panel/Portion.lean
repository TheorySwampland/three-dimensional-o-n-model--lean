module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Additional
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel.Residual
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Marks.Last

/-! Keep the newly added chain separate from the earlier ones. Moving its assigned probes to the front is an exact equality on the finite graph. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel

open MeasureTheory Filter Set
open scoped ENNReal Topology
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J] [Nonempty I]
  {W : J → I → ℝ} {U S : Finset J} {q r : I → ℝ}

namespace Trial
variable (A : Trial J)

abbrev kernel := mix A.graph A.w A.w
abbrev tagged (U : Finset J) := Marks.assigned (Marks.coeff A.W) U A.kernel

def portion (k : ℕ) (U S : Finset J) :=
  act (A.tagged U) (iterate A.kernel k (weighted A.graph A.W S)) 1 / Z A.graph 1

def cleared (k : ℕ) (U : Finset J) :=
  ∫ r, A.product U r * family A.graph A.w k r ∂A.law 1

theorem extra_nonneg (k : ℕ) (S : Finset J) : 0 ≤ A.extra k S :=
  Marks.integral_nonneg _ _ _ fun _ hr _ => mixed_nonneg _ A.ordinary _ A.double S hr

theorem extra_bound (k : ℕ) (S : Finset J) : A.extra k S ≤ A.joint 1 S 1 := by
  have hi := Marks.ensemble_finite A.graph A.ordinary k
  have hu := integral_mono_ae (Marks.ensemble_integrable _ A.ordinary k
    (mixed_cont A.graph A.w 1 A.W S)) (integrable_const (A.joint 1 S 1))
    ((Marks.ensemble_bound A.graph A.w k).mono fun r hr =>
      mixed_mono _ A.ordinary _ A.double S hr.2)
  rw [integral_const,Marks.family_real _ A.ordinary,smul_eq_mul] at hu
  exact hu.trans (mul_le_of_le_one_left (mixed_nonneg _ A.ordinary _ A.double _ zero_le_one)
    (A.power_bound k).2)

theorem extra_eq (k : ℕ) (S : Finset J) :
    ENNReal.ofReal (A.extra k S) =
      ∑ U ∈ S.powerset, A.portion k U (S \ U) := by
  let : Nonempty ↥A.box := ⟨⟨0,A.inside⟩⟩
  let F := fun U => act (A.tagged U) (weighted A.graph A.W (S \ U))
  have hm (U) : Measurable (F U) := measurable_act _ (measurable_weighted ..)
  have he : iterate A.kernel k
      (fun r => Z A.graph r * ENNReal.ofReal (A.joint 1 S r)) 1 =
      iterate A.kernel k (fun r => ∑ U ∈ S.powerset, F U r) 1 :=
    Marks.iterate_congr _ _ zero_le_one fun _ hr _ =>
      action _ A.ordinary A.double _ hr
  rw [extra,law,Marks.integral_eq _ A.ordinary _ (mixed_cont ..)
    (fun _ hr _ => mixed_nonneg _ A.ordinary _ A.double _ hr)]
  change iterate A.kernel k
    (fun r => Z A.graph r * ENNReal.ofReal (A.joint 1 S r)) 1 / Z A.graph 1 = _
  rw [he,Marks.iterate_sum _ _ _ (f := F) (fun U _ => hm U),div_eq_mul_inv,Finset.sum_mul]
  refine Finset.sum_congr rfl fun U _ => ?_
  unfold F
  rw [portion,Marks.iterate_swap _ _ _ (measurable_weighted ..),div_eq_mul_inv]

theorem extra_real (k : ℕ) (S : Finset J) :
    A.extra k S = ∑ U ∈ S.powerset, (A.portion k U (S \ U)).toReal := by
  rw [← ENNReal.toReal_ofReal (A.extra_nonneg k S),A.extra_eq,ENNReal.toReal_sum]
  intro U hu
  exact ne_top_of_le_ne_top (by rw [← A.extra_eq];exact ENNReal.ofReal_ne_top)
    (Finset.single_le_sum (f := fun U => A.portion k U (S \ U)) (fun _ _ => zero_le) hu)

omit [Fintype J] [DecidableEq J] in
theorem cleared_error (k : ℕ) (U : Finset J) :
    |A.moment 1 U - A.cleared k U| ≤
      Real.sqrt (A.time 1 (U.card*2)) * Real.sqrt (1-A.power (1+k)) :=
  Marks.gap_le _ A.ordinary A.unit A.double A.envelope _ _
end Trial

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Chain.Panel
end
