module

public import ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain.Law

/-! Measurability in the records, without a positivity requirement.
The terminal expansion gives the partition as a countable sum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain

open Finset MeasureTheory PhaseDiagram
open Leaf (Side corner)
open Five.Angular (Flow)
open Large.Plane (tablePartition)
open scoped Classical

variable {V E : Type} {m : ℕ}

variable [Fintype E] {X : Type*} [MeasurableSpace X] (u v : E → V)
  {k : X → Side E → ℝ} {c : X → Step E m → ℝ} {t : X → E → ℝ}

theorem measurable_base (hk : Measurable k) (ht : Measurable t) (n : Flow (Side E)) :
    Measurable (fun x => base u v (k x) (t x) n) := by
  simp only [base, Five.Angular.atom, XY.Current.sector, one_mul]
  split
  · refine Finset.measurable_prod _ fun a _ => ?_
    simp only [Five.Angular.rate, Five.Angular.bias, shift]
    split_ifs <;> fun_prop
  · exact measurable_const

theorem measurable_weight (hk : Measurable k) (hc : Measurable c) (ht : Measurable t)
    (n : Flow (Side E)) :
    Measurable (fun x => weight u v (k x) (c x) (t x) n) :=
  (measurable_base u v hk ht n).mul (Finset.measurable_prod _ fun a _ =>
    (Bessel.continuous_I _).measurable.comp ((measurable_pi_apply a).comp hc))

theorem measurable_divisor (hc : Measurable c) :
    Measurable (fun x => divisor (c x)) :=
  Finset.measurable_prod _ fun a _ =>
    (Bessel.continuous_I _).measurable.comp ((measurable_pi_apply a).comp hc)

theorem measurable_normal (hk : Measurable k) (hc : Measurable c) (ht : Measurable t)
    (n : Flow (Side E)) :
    Measurable (fun x => normal u v (k x) (c x) (t x) n) := by
  simp_rw [← weight_div]
  exact (measurable_weight u v hk hc ht n).div (measurable_divisor hc)

variable [Fintype V]

theorem measurable_Z (hk : Measurable k) (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun x => Z u v (k x) (c x) (t x)) := by
  simp_rw [← (hasSum_weight u v _ _ _).tsum_eq]
  exact Measurable.tsum (measurable_weight u v hk hc ht)

theorem measurable_partition (hk : Measurable k) (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun x => partition u v (k x) (c x) (t x)) :=
  (measurable_Z u v hk hc ht).div (measurable_divisor hc)

theorem measurable_ratio (hk : Measurable k) (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun x => ratio u v (k x) (c x) (t x)) :=
  (measurable_Z u v hk hc ht).div (measurable_Z u v hk hc measurable_const)

theorem measurable_gain (hk : Measurable k) (hc : Measurable c) (ht : Measurable t) :
    Measurable (fun x => gain u v (k x) (c x) (t x)) :=
  (measurable_ratio u v hk hc ht).log

theorem measurable_law (hk : Measurable k) (hc : Measurable c) (ht : Measurable t)
    (n : Flow (Side E)) :
    Measurable (fun x => law u v (k x) (c x) (t x) n) :=
  (measurable_normal u v hk hc ht n).div (measurable_partition u v hk hc ht)

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Four.Chain
end
