module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Kernel.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A large positive core retains a superlinear even prediction gain after truncation. The estimate is uniform in the total mass once divided by the partition function. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)
open Source.Tail
open Source.Tail.Center (Window screen extra)
open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price reduced_mean)

variable {F : Frame} {f : Point 2 → ℝ} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {A B C D J K M P R p k w : ℝ}
    {n d : ℕ}

theorem Setup.total (h : Setup F f A B C D J R p n d) :
    response F f R (R/J) ≤ Center.total * price F f A C D J R p := by
  have ha := zero_lt_one.trans_le h.unit
  have he := Center.accumulate (f := fun k => response F f R (A*k))
    ((one_le_div ha).mpr h.size) h.price_nonneg h.start (fun _ hk _ hw _ => h.step hk hw)
  rw [mul_comm A,div_mul_cancel₀ _ ha.ne'] at he
  exact (le_abs_self _).trans he

theorem result (hν : IsFreeBoundaryState betaChi ν) (hB : 1 ≤ B) :
    ∃ p > (1:ℝ), ∃ J ≥ (10^6:ℝ), ∃ K ≥ (1:ℝ), ∃ C ≥ (1:ℝ), Target ν B p J K C := by
  obtain ⟨p,hp,C,hC,n,d,_,hg⟩ := gain hν
  obtain ⟨D,hD,ha⟩ := Band.allow hν hB
  let J : ℝ := max (10^6) (20000*(d:ℝ))
  let K : ℝ := max J (max (n:ℝ) (Center.total*C*20000^p*D))
  have hj : 10^6 ≤ J := le_max_left ..
  have hj₁ : 1 ≤ J := le_trans (by norm_num) hj
  have hk : J ≤ K := le_max_left ..
  refine ⟨p,hp.1,J,hj,K,hj₁.trans hk,2,by norm_num,?_⟩
  intro F hF hρ ht f hf A hA hthin R hr
  rw [Real.rpow_two] at hr
  have hK : 0 < K := zero_lt_one.trans_le (hj₁.trans hk)
  have hR : K ≤ R := (le_mul_of_one_le_right hK.le (one_le_pow₀ hA)).trans hr
  have hsize : A ≤ R/J := by
    rw [le_div_iff₀ (zero_lt_one.trans_le hj₁),mul_comm]
    exact (mul_le_mul hk (by nlinarith only [hA] : A ≤ A^2) (zero_le_one.trans hA) hK.le).trans hr
  have hs : Setup F f A B C D J R p n d :=
    ⟨by rwa [hF],hf,hB,hthin,hA,hsize,hC,hp,by rwa [hF],by rwa [hF],hD,
      hj.trans (hk.trans ht),hj.trans (hk.trans hR),hρ,le_max_right ..,hj₁,
      ((le_max_left ..).trans (le_max_right ..)).trans ht⟩
  have hh : Center.total*C*20000^p*D ≤ K := (le_max_right ..).trans (le_max_right ..)
  have hm := budget_nonneg F f J R
  have hR' := hK.trans_le hR
  have he := mul_le_mul_of_nonneg_right hh (show 0 ≤ A^2*R^(-p)*budget F f J R by positivity)
  dsimp only
  rw [Real.rpow_two]
  refine hs.total.trans (le_trans ?_ (he.trans_eq ?_))
  · exact le_of_eq (by unfold price; ring)
  unfold budget
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment.Kernel
end
