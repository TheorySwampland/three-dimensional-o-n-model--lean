module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Tower.Limit
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Separate the formal law into its real average, a relative perturbation and an absolute clipping allowance. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

variable {Ω I J Y : Type} [Fintype Ω] [Fintype I] [Fintype J] [Fintype Y]
    {k n p j : ℕ} {r δ R M K α : ℝ} {v w x y : Direction}
variable (Q : Model Ω) (T : Kernel Ω Y) (P : Kernel Ω I) (V : Kernel Ω J)

namespace Model

def mean (f : I → Direction) := ∑ i, C (Q.charge P i) * f i

def fare (k : ℕ) (r : ℝ) (f : I → Direction) :=
  ∑ i, Q.charge P i * testNorm k r (f i)

theorem fare_nonneg (k : ℕ) (r : ℝ) (f : I → Direction) : 0 ≤ Q.fare P k r f :=
  sum_nonneg fun _ _ => mul_nonneg (Q.charge_nonneg ..) (apply_nonneg ..)

theorem fare_mean (k : ℕ) (r : ℝ) (f : I → Direction) :
    testNorm k r (Q.mean P f) ≤ Q.fare P k r f := by
  unfold mean fare
  refine (map_sum_le_sum ..).trans (sum_le_sum fun i _ => ?_)
  exact (scaled ..).trans_eq (by rw [abs_of_nonneg (Q.charge_nonneg ..)])

def Faithful (k : ℕ) (r δ η : ℝ) :=
  ∀ f : I → Direction, ∀ K : ℝ, 0 ≤ K → (∀ i, testNorm k r (f i) ≤ K) →
    testNorm k r (Q.law (report P f) - Q.mean P f) ≤ δ*Q.fare P k r f + η*K

theorem tail_le (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ)
    (h : coeff 0 v = 1) (p : ℕ) :
    testNorm k r (v-1) ≤ δ + (r/δ)^p * (1+testNorm k 1 v)^(p+1) := by
  have ht := WordJet.test_positive hr hu k v
  rw [h,map_one] at ht
  have hn := apply_nonneg (testNorm k 1) v
  by_cases h' : testNorm k r (v-1) ≤ δ
  · exact h'.trans (le_add_of_nonneg_right (by positivity))
  have hh : 1 ≤ r/δ * (1+testNorm k 1 v) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hd,one_mul]
    exact (le_of_not_ge h').trans
      (ht.trans (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hr))
  have hi := ht.trans ((mul_le_of_le_one_left hn hu).trans (le_add_of_nonneg_left zero_le_one))
  rw [pow_succ,← mul_assoc,← mul_pow]
  exact hi.trans ((le_mul_of_one_le_left (by positivity) (one_le_pow₀ hh)).trans
    (le_add_of_nonneg_left hd.le))

end Model

namespace Model

theorem faithful {η : ℝ} (hr : 0 ≤ r) (hu : r ≤ 1) (hd : 0 < δ)
    (h : (r/δ)^p * Q.price P k (p+1) ≤ η) : Q.Faithful P k r δ η := by
  intro f B hB hf
  rw [Q.measured,mean,← sum_sub_distrib]
  refine (map_sum_le_sum ..).trans (le_trans ?_
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right h hB)))
  simp only [fare,price,moment,mul_sum,sum_mul,← sum_add_distrib]
  refine sum_le_sum fun i _ => ?_
  have hp := Q.charge_nonneg P i
  let x := Q.tilt P i
  let a := Q.charge P i
  rw [show C a*x*f i - C a*f i = C a*((x-1)*f i) by ring]
  refine (scaled ..).trans ?_
  rw [abs_of_nonneg hp]
  have ht : testNorm k r (x-1) ≤ δ + (r/δ)^p * (1+testNorm k 1 x)^(p+1) :=
    tail_le hr hu hd (Q.density_zero _) p
  refine (mul_le_mul_of_nonneg_left ((map_mul_le_mul _ _ _).trans
    (mul_le_mul_of_nonneg_right ht (apply_nonneg ..))) hp).trans ?_
  rw [add_mul,mul_add]
  refine add_le_add (mul_left_comm ..).le ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (hf i) ?_) hp).trans_eq
    (by ring)
  have hn := apply_nonneg (testNorm k 1) x
  positivity

end Model

namespace Model

variable {Q P} {η : ℝ}

theorem Faithful.bound (h : Q.Faithful P k r δ η) (f : I → Direction)
    (hK : 0 ≤ K) (hf : ∀ i, testNorm k r (f i) ≤ K) :
    testNorm k r (Q.law (report P f)) ≤ (1+δ)*Q.fare P k r f + η*K := by
  have hc := map_add_le_add (testNorm k r) (Q.law (report P f)-Q.mean P f) (Q.mean P f)
  rw [sub_add_cancel] at hc
  exact hc.trans ((add_le_add (h f K hK hf) (Q.fare_mean ..)).trans_eq (by ring))

theorem Faithful.change (h : Q.Faithful P k r δ η) (f g : I → Direction)
    (hK : 0 ≤ K) (hf : ∀ i, testNorm k r (f i - g i) ≤ K) :
    testNorm k r (Q.law (report P f)-Q.law (report P g)) ≤ (1+δ)*Q.fare P k r (f-g) + η*K := by
  have he : Q.law (report P f)-Q.law (report P g) = Q.law (report P (f-g)) := by
    simp only [Model.law,report,Pi.sub_apply,mul_sub,sum_sub_distrib]
  rw [he]
  exact h.bound _ hK hf

end Model

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
