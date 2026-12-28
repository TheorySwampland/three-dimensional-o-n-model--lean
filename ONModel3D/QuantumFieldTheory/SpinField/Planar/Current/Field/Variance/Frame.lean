module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Score.Balance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Contact.Integral
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Return.Slot
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment.Bounded

/-! Center the difference of the same-layer and opposite-layer
observables, and test it against the number of common field pairs.
The two responses are combined before estimating either covariance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance

open MeasureTheory StatisticalMechanics
open PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open Susceptibility.Average (Rotor)
open Pair.Tape (Draw law site width one ratio pattern)
open Score (across shared payment fixed divided secondValue slope)
open scoped Classical

set_option synthInstance.maxSize 1024

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq V] {R : Rotor V E}

def within (x : V) (ω : Draw R) := site ω.2.2 x

def between (x : V) (ω : Draw R) := across ω x

def residual (x : V) (ω : Draw R) :=
  within x ω - 2 * R.moment x 2 * between x ω + R.moment x 2 ^ 2

def center (ω : Draw R) := shared ω - secondValue R 1 1

def aggregate (ω : Draw R) := ∑ x : V, residual x ω

theorem within_nonneg (x : V) (ω : Draw R) : 0 ≤ within x ω :=
  (pattern ω.2.2).site_nonneg _

theorem between_nonneg (x : V) (ω : Draw R) : 0 ≤ between x ω :=
  Score.across_nonneg ω x

theorem between_le (x : V) (ω : Draw R) : between x ω ≤ 1 :=
  (mul_le_of_le_one_right (Pair.Tape.ratio_nonneg ..)
    (Twist.Return.Slot.ratio_le_one ω.2.2 x Score.up)).trans
    (Twist.Return.Slot.ratio_le_one ω.2.1 x Score.up)

variable (R)

theorem within_bounded (x : V) : Bounded (within (R := R) x) := by
  refine ⟨measurable_of_countable _,1,fun ω => ?_⟩
  rw [abs_of_nonneg (within_nonneg _ _)]
  exact (pattern ω.2.2).site_le _

theorem between_bounded (x : V) : Bounded (between (R := R) x) := by
  refine ⟨measurable_of_countable _,1,fun ω => ?_⟩
  rw [abs_of_nonneg (between_nonneg _ _)]
  exact between_le _ _

theorem residual_bounded (x : V) : Bounded (residual (R := R) x) :=
  ((within_bounded R x).sub ((between_bounded R x).const_mul _)).add (Bounded.const _)

theorem aggregate_bounded : Bounded (aggregate (R := R)) :=
  Bounded.sum _ (fun x => residual_bounded R x)

variable {R}

theorem bounded_times {f g : Draw R → ℝ} (hf : Bounded f) (hg : Integrable g (law R)) :
    Integrable (fun ω => f ω * g ω) (law R) := by
  obtain ⟨C,hC⟩ := hf.bound
  exact hg.bdd_mul hf.meas.aestronglyMeasurable (ae_of_all _ hC)

variable (R)

theorem center_integrable : Integrable center (law R) :=
  (Score.shared_mean R).1.sub (integrable_const _)

theorem within_mean (x : V) : (∫ ω, within x ω ∂law R) = R.moment x 2 ^ 2 :=
  Pair.Tape.right_mean R x

theorem residual_mean (x : V) (hm : (∫ ω, between x ω ∂law R) = R.moment x 2) :
    (∫ ω, residual x ω ∂law R) = 0 := by
  have hi := within_bounded R x
  have hj := (between_bounded R x).const_mul (2 * R.moment x 2)
  unfold residual
  rw [integral_add ((hi.sub hj).integrable _) (integrable_const _),
    integral_sub (hi.integrable _) (hj.integrable _),integral_const_mul,hm,within_mean,
    integral_const,probReal_univ,one_smul]
  ring

theorem within_shared (x : V) :
    (∫ ω, within x ω * shared ω ∂law R) ≤ (∫ ω, fixed R x ω ∂law R) +
      ∫ ω, payment (width (one x)) ω ∂law R := by
  rw [← integral_add (Score.fixed_integral R x).1 (Contact.payment_integrable R x)]
  refine integral_mono (bounded_times (within_bounded R x) (Score.shared_mean R).1)
    ((Score.fixed_integral R x).1.add (Contact.payment_integrable R x)) (fun ω => ?_)
  have ht := Score.one_layer (k := width (one x)) ω
  rw [Pair.Tape.ratio_site] at ht
  exact ht

theorem between_shared (x : V) :
    (∫ ω, divided R x ω ∂law R) ≤ ∫ ω, between x ω * shared ω ∂law R :=
  integral_mono (Score.divided_integral R x).1
    (bounded_times (between_bounded R x) (Score.shared_mean R).1)
    (fun ω => Score.two_singletons ω x)

theorem residual_shared (x : V) :
    (∫ ω, residual x ω * shared ω ∂law R) + slope R x ^ 2 ≤
      ∫ ω, payment (width (one x)) ω ∂law R := by
  let U := R.moment x 2
  have he (ω : Draw R) :
      residual x ω * shared ω = within x ω * shared ω -
        2 * U * (between x ω * shared ω) + U ^ 2 * shared ω := by
    unfold U residual
    ring
  have hb := (Score.shared_mean R).1
  have hi := bounded_times (within_bounded R x) hb
  have hj := (bounded_times (between_bounded R x) hb).const_mul (2 * U)
  have hk : Integrable (fun ω => within x ω * shared ω -
      2 * U * (between x ω * shared ω)) (law R) := hi.sub hj
  simp_rw [he]
  rw [integral_add hk (hb.const_mul _),integral_sub hi hj,integral_const_mul,integral_const_mul]
  have hu : 0 ≤ 2 * U := mul_nonneg zero_le_two (R.read_nonneg _)
  unfold U
  linarith only [Score.cancel R x,within_shared R x,
    mul_le_mul_of_nonneg_left (between_shared R x) hu]

theorem centered (x : V) (hm : (∫ ω, between x ω ∂law R) = R.moment x 2) :
    (∫ ω, residual x ω * center ω ∂law R) + slope R x ^ 2 ≤
      ∫ ω, payment (width (one x)) ω ∂law R := by
  simp only [center,mul_sub]
  have hi := residual_bounded R x
  rw [integral_sub (bounded_times hi (Score.shared_mean R).1)
      ((hi.integrable _).mul_const _),integral_mul_const,residual_mean _ _ hm,
      zero_mul,sub_zero]
  exact residual_shared R x

theorem test (hm : ∀ x, (∫ ω, between x ω ∂law R) = R.moment x 2) :
    (∫ ω, aggregate ω * center ω ∂law R) + (∑ x, slope R x ^ 2) ≤ Contact.charge R := by
  simp only [aggregate,Finset.sum_mul]
  rw [integral_finsetSum _ (fun x _ => bounded_times (residual_bounded R x)
    (center_integrable R)),← Finset.sum_add_distrib]
  exact Finset.sum_le_sum (fun _ _ => centered R _ (hm _))

def variation := ∫ ω, aggregate ω ^ 2 ∂law R

theorem variation_nonneg : 0 ≤ variation R := integral_nonneg fun _ => sq_nonneg _

theorem centered_square :
    (∫ ω, aggregate ω * center ω ∂law R) ^ 2 ≤ variation R * ∫ ω, center ω ^ 2 ∂law R := by
  refine Contact.integral_square (((aggregate_bounded R).pow 2).integrable _)
    (Score.centered_shared R).1 (bounded_times (aggregate_bounded R) (center_integrable R))
    (fun _ => sq_nonneg _) (fun _ => sq_nonneg _) ?_
  exact fun _ => (mul_pow ..).le

theorem slope_square (hm : ∀ x, (∫ ω, between x ω ∂law R) = R.moment x 2) :
    (∑ x, slope R x ^ 2)^2 ≤
      32 * Score.firstValue R 1 1 * Contact.collision R +
        2 * variation R * ∫ ω, center ω ^ 2 ∂law R := by
  let J := ∫ ω, aggregate ω * center ω ∂law R
  have ht : (∑ x, slope R x ^ 2) ≤ Contact.charge R - J := by
    unfold J
    linarith only [test R hm]
  have hp := pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => sq_nonneg _) ht 2
  have h := sq_nonneg (Contact.charge R + J)
  unfold J at hp h
  linarith only [hp,h,Contact.charge_bound R,centered_square R]

theorem expand :
    variation R + Contact.collision R =
    ∑ x, ∑ y, ((∫ ω, residual x ω * residual y ω ∂law R) + Pair.Tape.repeated ![x,y] R) := by
  unfold variation aggregate Contact.collision
  simp only [sq,Finset.sum_mul_sum,Finset.sum_add_distrib]
  have hi (x y) := ((residual_bounded R x).mul (residual_bounded R y)).integrable (law R)
  rw [integral_finsetSum _ (fun x _ => integrable_finsetSum _ fun y _ => hi x y)]
  exact congrArg (· + _) (Finset.sum_congr rfl fun x _ =>
    integral_finsetSum _ (fun y _ => hi x y))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Field.Variance
end
