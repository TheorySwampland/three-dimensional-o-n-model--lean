module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal.Pair
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic.Terminal.Price
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Posterior.Recover
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Fold.Single
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result

/-! A separated odd pair has exactly one centered even factor.
The even prediction supplies the strict power gain and the odd
prediction carries the axial ratio to the new scale. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic

open Filter MeasureTheory QuantumFieldTheory.SpinField
open Planar.Stress.Fixed.Construction
open Planar.Stress.Fixed.Construction.Displacement
open Planar.Stress.Fixed.Construction.Displacement.Fold
open Planar.Scaling.Thermal
open Detect (Row)
open Detect.Displacement.Report (wall)
open Detect.Displacement.Posterior (normMoment normMoment_nonneg)

variable {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

namespace Terminal

variable {n r z a b : ℕ} {p K B F D T : ℝ}

private theorem product (h : Detect.Displacement.Fold.Costs β ν n (3*r) p K B)
    (hp : Detect.Displacement.Fold.Predicted β p K D T z r)
    (ho : OddBound β ν n (3*r) F) (hz : 0 < z) (hD : 0 < D)
    (ha : a ≤ n) (hb : b ≤ n) (hab : Odd (a+b)) :
    normMoment β (height z r) 6 (wall β (height z r) (factor ν (3*r) 0 a)) *
      normMoment β (height z r) 6 (wall β (height z r) (factor ν (3*r) 1 b)) ≤
        D * (F * Direction.weight ν false (3*r) (height z r) * (T * (1/(z:ℝ))^p))^6 := by
  have he (i : Fin 2) (m : ℕ) (hm : m ≤ n) (he : Even m) :
      normMoment β (height z r) 6 (wall β (height z r) (factor ν (3*r) i m)) ≤
        D * (T * (1/(z:ℝ))^p)^6 := by
    rw [factor, ite_eq_left he]
    exact hp _ (h.source i (m/2) (by omega))
  have hu (i : Fin 2) (m : ℕ) (hm : m ≤ n) (he : ¬ Even m) :
      normMoment β (height z r) 6 (wall β (height z r) (factor ν (3*r) i m)) ≤
        (F * Direction.weight ν false (3*r) (height z r))^6 := by
    rw [factor, ite_eq_right he]
    exact ho i m hm (Nat.not_even_iff_odd.mp he) _ (height_lower hz r)
  have hne := Nat.not_even_iff_odd.mpr hab
  rw [Nat.even_add] at hne
  by_cases h₁ : Even a
  · have h₂ : ¬ Even b := by simpa only [h₁, true_iff] using hne
    refine (mul_le_mul (he 0 a ha h₁) (hu 1 b hb h₂) (normMoment_nonneg ..)
      (by positivity)).trans_eq ?_
    rw [mul_pow (_ * Direction.weight ..),mul_right_comm D, mul_assoc]
  · have h₂ : Even b := by simpa [h₁] using hne
    refine (mul_le_mul (hu 0 a ha h₁) (he 1 b hb h₂) (normMoment_nonneg ..)
      (by positivity)).trans_eq ?_
    rw [mul_pow (_ * Direction.weight ..),mul_left_comm]

end Terminal

theorem terminal [NonGaussian.IsBoundaryPhase β] (hν : Row β ν)
    (ha : Determinant.AxialPower β) (ho : Direction.WallPower β ν false) : Terminal β ν := by
  intro n η hη
  have ht := Planar.Current.bounded_twist
  obtain ⟨σ,V,L,hσ,hV,hL,h₁,h₂⟩ := WallGate.Thin.power ht
  obtain ⟨p,hp,hp'⟩ := exists_between (show (1:ℝ) < min (3/2) (2*σ) by
    rw [lt_min_iff]; constructor <;> linarith)
  obtain ⟨h₃,h₄⟩ := lt_min_iff.mp hp'
  have hp₀ : 0 < p := by linarith
  obtain ⟨m,hm⟩ := Detect.Displacement.Fold.momentRate_of_power h₁ h₂ (by linarith) hV hL hp₀ h₄
  obtain ⟨K,B,_,_,h⟩ := Detect.Displacement.Fold.costs ht hp₀ hm n
  obtain ⟨e,C,E,hC⟩ := Detect.Displacement.Posterior.costs ht
  obtain ⟨b,d,_,D,T,hD,hT,hu⟩ := Detect.Displacement.Posterior.sixth ht h₃ K
  obtain ⟨F,hF,hodd⟩ := Terminal.odd_bound hν ha ho n
  obtain ⟨M,hM⟩ := Direction.growth hν.free ha
  obtain ⟨j,hj⟩ := Terminal.shrink hν.free hM hp hη d (by positivity : 0 < 1+C^2*D) hF hT
  let z := Odd.width d ^ j
  have hz : 0 < z := pow_pos (Posterior.width_pos d) _
  have hl : Tendsto (fun r : ℕ => 3*r) atTop atTop :=
    tendsto_atTop_mono (fun r => Nat.le_mul_of_pos_left r (by decide : 0 < 3)) tendsto_id
  refine ⟨z,hz,8 * output z,?_⟩
  filter_upwards [hl.eventually h, hl.eventually hodd, eventually_ge_atTop e,
    eventually_ge_atTop b, eventually_gt_atTop 0] with r hr hpow he hb hr' s hs A hA hh a c hac hcc hac'
  have hpost : Detect.Displacement.Fold.Predicted β p K D T z r := by
    intro X hX
    have hv := hu β inferInstance (3*r) j (by omega) X hX
    dsimp only at hv
    rw [ratio hr'] at hv
    exact hv
  have hpair := Terminal.product (hr β ν hν) hpost hpow hz hD hac hcc hac'
  have ht' := height_lower hz r
  have hR := height_output z r
  rw [Nat.mul_assoc] at hs
  have hw := Direction.weight_pos hν.free false (by omega : 0 < 3*r)
    (by omega : 0 < height z r)
  have hterm := Terminal.pair hν (hC β inferInstance) (by omega) ht'
    (by omega : height z r + 16 * height z r < s) (by omega) hac' hD
    (by positivity) hpair hh
  rw [hR] at hterm
  exact hterm.trans (hj r s hr' A hA)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Magnetic
