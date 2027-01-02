module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Mean
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite.Direct
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Use moment order d times k. The conditional scale absorbs the conversion to degree d and returns exactly the required order after averaging. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite

open Finset UniqueCFT.Report PowerSeries
open Meet.Taylor (response series partition)
open WordJet (read)
open Chain.Scale.Report.Gain.Carrier.Balance (Moment)


theorem tilt (d k : ℕ) (hd : 2 ≤ d) (hk : 1 ≤ k) :
    ∃ I ≥ 1, ∃ C > (0:ℝ), Tilt d k I C := by
  have hI : 1 ≤ d*k := Nat.mul_pos (by omega) hk
  have hd' : d ≤ d*k := Nat.le_mul_of_pos_right d hk
  have hC := price_pos d
  have hc := zero_lt_one.trans_le (count_one d)
  refine ⟨d*k,hI,price d * count d,mul_pos hC hc,?_⟩
  intro X Y _ _ p q z H V f ε he _ hV hf hH h
  refine ⟨by positivity,?_⟩
  have hr := score_mean (p := p) (V := V) (f := f) he (show 1 ≤ d by omega) hH
    (fun i hi => h i hi 1 (Or.inr rfl)) (fun i hi => h i hi f (Or.inl rfl))
  calc
    _ ≤ z.mean (fun y => price d ^ k * score d (d*k) (p y) (q y) H V f ε) := by
      refine z.mean_mono fun y => ?_
      obtain ⟨w,hw,hr,hq,h₀,h₁⟩ :=
        pointwise (p y) (q y) H V f hI (show 1 ≤ d by omega) he
      have hh := direct (he.trans_le hw) hd' hI hq (fun x => (hV x).trans hw) hf h₀ h₁
      refine (pow_le_pow_left₀ (abs_nonneg _) hh k).trans_eq ?_
      rw [mul_pow,← pow_mul,hr]
    _ ≤ price d ^ k * (count d * ε^(d*k)) := by
      rw [z.mean_const_mul]
      exact mul_le_mul_of_nonneg_left hr (pow_nonneg hC.le _)
    _ ≤ _ := by
      rw [mul_pow,mul_pow,pow_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (le_self_pow₀ (count_one d) (by omega)) (by positivity))
        (by positivity)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Whitney.Finite
end
