module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Amplitude
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover a small Hölder constant at the scalar from the translated field derivative bound. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far

open Critical NonGaussian Real Set Filter MeasureTheory Stress.Fixed
open Equator.Quiet.Profile
open Equator.Quiet.Profile.Insertion (Frame PositiveSource CompactSource)
open QFTInfra.Foundation (Point)
open QFTInfra.LatticeMaximalCorrelation (shift)
open Source Source.Tail
open Price (Paid)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {F : Frame} {z : Site}
    {f g : Point 2 → ℝ} {X Y : Observable}
    {A B C D H J K L M N R T U a b d k p q s u v w ε : ℝ}

open Source.Insertion (cov)
open Source.Expansion (Series Family measured affine)
open Equator.Quiet.Profile.Insertion (Pricing)
variable {P : Pricing F.ν B} {V W : Family}

open Transport.Gradient (Input fee)
open Expansion (Schedule bill actual corrected)
variable {x l t r : ℝ} {ω : Point 2 → ℝ} {S : Schedule F.ν B}

open Source.Lattice (Units scalePrice stretch lengthCost sourcePrice fieldCost chartDecay)
open Equator.Quiet.Profile.Insertion (cut cut_mem Edge)
variable {c y p₀ : Point 2} {σ m : ℝ}

namespace Chart

variable (h : Chart F B C D K R t σ L c)
include h

theorem lipschitz (hz : ‖F.position z‖ = R) (hy : dist y (F.position z) ≤ 1) :
    |field F L t σ c y - field F L t σ c (F.position z)| ≤ dose R * dist y (F.position z) := by
  have hh := h.data.positive
  have hi := h.pass.field_lipschitz h.law h.data.field h.data.price h.data.edge hh h.size
    (p := y+c) (q := F.position z+c) (by rwa [dist_add_right])
  rw [dist_add_right] at hi
  have hc := (abs_nonneg _).trans (h.data.price 0)
  have hm := Lattice.sourcePrice_pos h.data.field.1 h.pass.one
  have hk := zero_lt_one.trans_le (Lattice.lengthCost_one h.pass.one)
  have hf : 0 ≤ fieldCost K B C D := by unfold fieldCost; positivity
  have ht : Band.Thin (R^(1/10:ℝ)) (fun x => fieldCost K B C D * chartDecay (x+c)) := by
    intro x
    refine (mul_le_mul_of_nonneg_left (translate h.center x) hf).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h.price.2.2 (Lattice.chartDecay_pos x).le
  have hR := zero_lt_one.trans_le h.big
  have ho := offset (by positivity) (h.rates.2.2.2.trans
    (rpow_le_rpow_of_exponent_le h.big (by norm_num))) ht h.big (x := F.position z)
      (by rw [hz]; linarith only [hR])
  rw [field_eq,field_eq]
  exact hi.trans (mul_le_mul_of_nonneg_right ho dist_nonneg)

theorem patch {B' : ℝ} {S' : Schedule F.ν B'} (hz : ‖F.position z‖ = R)
    (hb : B^2+1 ≤ B') (hu : 1 ≤ S'.H) (ht : b ≤ 1/10^9) :
    Patch F S' z (field F L t σ c) (R^(1/10:ℝ)) b R := by
  have hf := Far.positive h.law h.data.field h.pass h.start (zero_lt_one.trans_le h.size) c
  have hr := zero_lt_one.trans_le h.big
  refine ⟨by linarith only [hb,sq_nonneg B],⟨hf.toCompactSource,fun x => ⟨(hf.range x).1,
    (hf.range x).2.trans (le_sub_iff_add_le.mpr hb)⟩⟩,Far.thin h.data.field h.pass h.center
    h.price.2.1,by positivity,h.rates.2.2.2,h.big,hz,?_⟩
  intro y hy
  have hi : dist y (F.position z) ≤ 1 := by linarith only [hy,ht]
  have he : dist y (F.position z) ≤ dist y (F.position z)^S'.σ := by
    simpa only [rpow_one] using rpow_le_rpow_of_exponent_ge_of_imp dist_nonneg hi
      (show S'.σ ≤ 1 by linarith only [S'.exponent.2,S'.T.E.test.small])
      (fun _ hy => (one_ne_zero hy).elim)
  have hd : 0 ≤ dose R := by unfold dose; positivity
  exact (h.lipschitz hz hi).trans (mul_le_mul (le_mul_of_one_le_left hd hu)
    he dist_nonneg (mul_nonneg (zero_le_one.trans hu) hd))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
