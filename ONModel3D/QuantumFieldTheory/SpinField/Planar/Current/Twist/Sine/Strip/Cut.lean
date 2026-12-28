module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Absorb
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Trail.Limit

/-! For the direct term, erase the field on the loop and bound it by
the critical charge-two kernel. The rest of the finite window is bounded
by the full second moment of a field-to-field path. The auxiliary field
in the direct term is removed after taking the thermodynamic limit. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip

open Filter MeasureTheory Finset StatisticalMechanics NonGaussian
open PhaseDiagram.Threshold (Side Cube project)
open Current.Field Trail
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {h k C : ℝ} {L : Side}

theorem slice (hh : 0 ≤ h) (hk : 0 ≤ k) (F : Finset Site)
    (hi : Set.InjOn (project L) (F : Set Site)) (z : Cube L) :
    2 * (∑ x ∈ F, periodicSine L h (project L x)) ≤
      (∑ x ∈ F, neutral (rotor L hk) (project L x) 0) +
      ∑ y, expectation (rotor L hh) (time z * time y) := by
  have hm : Set.InjOn (fun x => z - project L x) (F : Set Site) :=
    fun x hx y hy he => hi hx hy (sub_right_injective he)
  have ht : (∑ x ∈ F, expectation (rotor L hh) (time z * time (z - project L x))) ≤
      ∑ y, expectation (rotor L hh) (time z * time y) := by
    rw [← sum_image (f := fun y => expectation (rotor L hh) (time z * time y)) hm]
    exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ =>
      expectation_nonneg _ (mul_nonneg (time_nonneg _) (time_nonneg _))
  refine le_trans ?_ (add_le_add le_rfl ht)
  rw [mul_sum,← sum_add_distrib]
  refine sum_le_sum fun x _ => ?_
  have hv := pair_split hh z (z - project L x)
  rw [sub_sub_cancel] at hv
  rw [hv]
  refine add_le_add ?_ le_rfl
  refine (direct_compare _ _ _).trans ((direct_le_neutral _ _ _).trans
    ((periodic_zero hh hk _ _).trans_eq ?_))
  rw [periodic_neutral hk z _,sub_sub_cancel]

theorem periodic (hh : 0 < h) (hk : 0 ≤ k) (F : Finset Site)
    (hi : Set.InjOn (project L) (F : Set Site)) :
    h * magnet h * (2 * ∑ x ∈ F, periodicSine L h (project L x)) ≤
      h * magnet h * (∑ x ∈ F, neutral (rotor L hk) (project L x) 0) + squareTime L hh.le := by
  have hu := sum_le_sum (s := univ) fun z _ => slice hh.le hk F hi z
  rw [sum_add_distrib,sum_const,sum_const,card_univ,nsmul_eq_mul,nsmul_eq_mul] at hu
  have he := duration_second (rotor L hh.le) univ id
  simp only [id_eq] at he
  rw [← he] at hu
  have hn : 0 < (Fintype.card (Cube L) : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  apply le_of_mul_le_mul_left _ hn
  unfold squareTime clock
  rw [mul_add,mul_div_cancel₀ _ hn.ne']
  linarith only [mul_le_mul_of_nonneg_left hu (mul_pos hh (magnet_pos hh)).le]

theorem window_le (hν : IsFreeBoundaryState betaChi ν) (hh : 0 < h) (R : ℕ)
    (hf : ∀ᶠ L in atTop, squareTime L hh.le ≤ C) :
    h * magnet h * (2 * ∑ x ∈ box R, sine h x) ≤ h * magnet h * Charge.mass ν R + C := by
  have hz := tendsto_finsetSum (box R) fun x _ => charge_removal hν x
  refine ge_of_tendsto ((hz.const_mul (h * magnet h)).add_const C) ?_
  filter_upwards [self_mem_nhdsWithin] with k hk
  have hk' : 0 < k := hk
  have ht := tendsto_finsetSum (box R) fun x _ => charge_limit hk' x
  have hu := tendsto_finsetSum (box R) fun x _ => sine_limit hh x
  refine le_of_tendsto_of_tendsto ((hu.const_mul 2).const_mul (h * magnet h))
    ((ht.const_mul (h * magnet h)).add_const C) ?_
  filter_upwards [hf,Susceptibility.Kernel.eventually_injOn (box R)] with L hL hi
  exact (periodic hh hk'.le (box R) hi).trans (add_le_add le_rfl hL)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Sine.Strip
