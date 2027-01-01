module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Center.Price
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The central cutoff estimate at a fixed fraction of the displacement.
The cutoff factor and the exponent are independent of the source and
of the two charged readings. -/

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

theorem central (hν : IsFreeBoundaryState betaChi ν) :
    ∃ p ∈ Ioc (1:ℝ) (9/8), ∃ C ≥ (10^4:ℝ), ∃ R₀ ≥ C, Central ν p C R₀ := by
  obtain ⟨p,hp,A,hA,K,N,hK,hr⟩ := Center.remote hν
  obtain ⟨D,U,hd⟩ := Shield.packing ν
  let C := max (20000*(K:ℝ)) (Center.total * Center.rate p A D)
  let R₀ := max (max C (10^6)) (max (N:ℝ) ((U:ℝ)*10^5))
  have h₁ : 20000*(K:ℝ) ≤ C := le_max_left ..
  have h₂ : Center.total * Center.rate p A D ≤ C := le_max_right ..
  have hc : 10^4 ≤ C := by
    linarith only [h₁,show (1:ℝ) ≤ K by exact_mod_cast hK]
  have h₃ : C ≤ R₀ := le_max_of_le_left (le_max_left ..)
  have h₄ : 10^6 ≤ R₀ := le_max_of_le_left (le_max_right ..)
  have h₅ : (N:ℝ) ≤ R₀ := le_max_of_le_right (le_max_left ..)
  have h₆ : (U:ℝ)*10^5 ≤ R₀ := le_max_of_le_right (le_max_right ..)
  refine ⟨p,hp,C,hc,R₀,h₃,?_⟩
  intro F hF hρ ht z R hR f X Y B M J L P hX hY
  have he : U ≤ Center.pin F := by
    have hu : (U:ℝ) ≤ exp F.t / 10^5 := by linarith only [h₆.trans ht]
    exact Nat.cast_le (α := ℝ) |>.mp (hu.trans (Nat.le_ceil _))
  have hi : Center.Chain F f X Y z B M J L P p A D R C K N U :=
    ⟨hX,hY,by rwa [hF],by rwa [hF],hd,hp,hA,rfl,
      ⟨h₄.trans ht,h₄.trans hR,hρ,h₁,by linarith only [hc],h₅.trans ht⟩,he⟩
  refine (hi.price_total (h₃.trans hR)).trans ?_
  have hm := hX.nonneg
  have hj := zero_lt_one.trans_le hX.large
  have hl := zero_lt_one.trans_le hX.unit
  have hP := (prediction_nonneg ..).trans hY.price
  have hs : 0 < R := lt_of_lt_of_le (by norm_num) (h₄.trans hR)
  unfold Center.cost
  exact (le_of_eq (by ring)).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h₂ hm) hj.le) hl.le)
      hP) (by positivity : 0 ≤ R^(-p)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Source.Tail
end
