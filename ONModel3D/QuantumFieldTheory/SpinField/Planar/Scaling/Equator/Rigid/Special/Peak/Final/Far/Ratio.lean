module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Dose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Middle.Charge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Normalize the analytic and physical readings by the same initial partition function. -/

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

def ratio (F : Frame) (f g : Point 2 → ℝ) (V W : Family) (t : ℝ) :=
  Expansion.measured F (affine f g (t/2)) V W / (F.mass f)^2

theorem series (hv : Pole F P d 0 V M) (hw : Pole F P d z W N)
    (h : Window F P f g (F.mass f)) (hd : 20*d ≤ dist (F.position 0) (F.position z)) :
    Series (8*M*N*P.C^2) (ratio F f g V W) := by
  have hj := zero_lt_one.trans_le (Frame.mass_one P.free h.smooth h.base.toCompactSource h.base.nonneg)
  refine (((hv.series hw h hd).scale ((F.mass f)^2)⁻¹).mono (le_of_eq ?_)).congr
    (fun t _ => by rw [ratio,← div_eq_inv_mul])
  rw [abs_of_pos (by positivity : 0 < ((F.mass f)^2)⁻¹),Tail.turn]
  field_simp

theorem ratio_eq (V W : Family) (t : ℝ) :
    ratio F f g V W t = cov F (affine f g (t/2)) (V (affine f g (t/2))) (W (affine f g (t/2))) *
      (F.mass (affine f g (t/2)) / F.mass f)^2 := by
  rw [ratio,Expansion.measured,div_pow,mul_div_assoc]

theorem ratio_zero (h : Window F P f g (F.mass f)) (V W : Family) :
    ratio F f g V W 0 = cov F f (V f) (W f) := by
  have hj := zero_lt_one.trans_le (Frame.mass_one P.free h.smooth h.base.toCompactSource h.base.nonneg)
  simp only [ratio_eq,zero_div,affine,zero_smul,add_zero,div_self hj.ne',one_pow,mul_one]

theorem mass (h : Window F P f g (F.mass f)) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1)
    (hg : PositiveSource (affine f g t) B) :
    F.mass (affine f g t) / F.mass f ∈ Icc 1 P.C := by
  have hj := zero_lt_one.trans_le (Frame.mass_one P.free h.smooth h.base.toCompactSource h.base.nonneg)
  have hf := h.base.toCompactSource
  have hc := Expansion.compact hf h.direction.toCompactSource 1
  refine ⟨(one_le_div hj).mpr (Frame.mass_mono P.free h.smooth hf hg.toCompactSource
    h.base.nonneg ?_),(div_le_iff₀ hj).mpr ((Frame.mass_mono P.free h.smooth hg.toCompactSource
      hc hg.nonneg ?_).trans h.mass_one)⟩
  · exact fun x => le_add_of_nonneg_right (mul_nonneg ht.1 (h.direction.nonneg x))
  exact fun x => add_le_add le_rfl (mul_le_mul_of_nonneg_right ht.2 (h.direction.nonneg x))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
