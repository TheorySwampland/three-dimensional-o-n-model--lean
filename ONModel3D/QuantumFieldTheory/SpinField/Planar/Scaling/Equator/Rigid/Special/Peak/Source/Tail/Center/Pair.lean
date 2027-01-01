module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The distant invariant reading sees just the centered internal
average of the source word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail

open Filter MeasureTheory Real Set Critical NonGaussian
open Stress.Fixed Stress.Fixed.Construction
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Equator.Quiet.Profile
open Insertion (Frame PositiveSource CompactSource)
open Price (Paid)

variable {F : Frame} {f : Point 2 → ℝ} {z : Site} {X Y : Observable}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {B M J L P k w R p C : ℝ}

namespace Center

open Gap.Infinity (reduced reduced_bounded reduced_support reduced_invariant reduced_price
  reduced_mean pairing_average shift_scalar two_box)

theorem reduce (hν : IsFreeBoundaryState betaChi F.ν)
    (hy : Distant F R Y P) (hx : IsBoundedObservable X) (z : Site) :
    Gap.pairing F.ν X (shift z Y) = Gap.pairing F.ν (reduced F.ν X) (shift z Y) := by
  have h := hy.reading
  have hc : IsScalarProbe Y := ⟨h.bounded,⟨_,h.support⟩,hy.invariant⟩
  have hp := shift_scalar z hc
  have he := (Displacement.shift_mean hν hc.bounded.1 z).trans h.mean_zero
  rw [pairing_average hν hx hp]
  simp only [Gap.pairing,reduced,Mesh.Grid.centered,sub_mul]
  rw [integral_sub ((hx.internalAverage.mul hp.bounded).integrable F.ν)
    ((hp.bounded.integrable F.ν).const_mul _),integral_const_mul,he,mul_zero,sub_zero]

def Remote (ν : ProbabilityMeasure (SpinConfiguration 2)) (p A : ℝ) (K N : ℕ) : Prop :=
  ∀ ⦃F : Frame⦄, F.ν = ν → ∀ ⦃R Y P⦄, Distant F R Y P → ∀ ⦃z : Site⦄,
    10*((wall F R:ℝ)+wall F R) < ‖z‖ → ∀ ⦃n : ℕ⦄, N ≤ n → K*n ≤ wall F R →
      ∀ ⦃X⦄, IsBoundedObservable X → DependsOn X (box n : Set Site) →
        |Gap.pairing F.ν X (shift z Y)| ≤
          A*((n:ℝ)/(wall F R:ℝ))^p*prediction X n*P

theorem remote (hν : IsFreeBoundaryState betaChi ν) :
    ∃ p ∈ Ioc (1:ℝ) (9/8), ∃ A > (0:ℝ), ∃ K N : ℕ, 1 ≤ K ∧ Remote ν p A K N := by
  obtain ⟨q,B,K,hq,hB,hK,hg⟩ := Gap.Infinity.gain hν Current.bounded_twist
  obtain ⟨D,hD,hd⟩ := Gap.Compact.productControl hν Current.bounded_twist
  obtain ⟨N,hN⟩ := eventually_atTop.mp hg
  refine ⟨min q (9/8),⟨lt_min hq (by norm_num),min_le_right ..⟩,
    D^2*B*(1+D),by positivity,K,max 2 N,hK,?_⟩
  intro F hF R Y P hy z hz n hn hw X hx hs
  have hn' := (le_max_left ..).trans hn
  have hl : n ≤ wall F R := (Nat.le_mul_of_pos_left n hK).trans hw
  have h₁ : 2 ≤ wall F R := hn'.trans hl
  have h₂ : 0 < (wall F R:ℝ) := by exact_mod_cast (show 0 < wall F R by omega)
  have h₃ : ⌊R*exp F.t/200⌋₊ ≤ wall F R := by
    unfold wall
    rcases le_total 0 R with h|h
    · exact Nat.floor_mono (by linarith only [mul_nonneg h (exp_pos F.t).le])
    rw [Nat.floor_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg h (exp_pos _).le) (by norm_num))]
    exact Nat.zero_le _
  have hp := hN n ((le_max_right ..).trans hn) _ (reduced_bounded ν hx)
    (reduced_support ν hs) (reduced_invariant ν ⟨hx,_,hs⟩) (reduced_mean ν hx) (wall F R) hw
  have hb := two_box hd h₁ hz (reduced_bounded ν hx) hy.reading.bounded
    (dependsOn_box_mono hl (reduced_support ν hs))
    (dependsOn_box_mono h₃ hy.reading.support) hp hy.price
  have hv : ((n:ℝ)/wall F R)^q ≤ ((n:ℝ)/wall F R)^min q (9/8) :=
    rpow_le_rpow_of_exponent_ge (by positivity)
      ((div_le_one h₂).mpr (by exact_mod_cast hl)) (min_le_left ..)
  rw [reduce (by rwa [hF]) hy hx,hF]
  exact hb.trans ((mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_right (mul_le_mul (mul_le_mul_of_nonneg_left hv hB.le)
      (reduced_price hd hD hn' hx hs) (prediction_nonneg ..) (by positivity))
      ((prediction_nonneg ..).trans hy.price)) (sq_nonneg D)).trans_eq (by ring))

end Center

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
