module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Oscillation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Tail.Chart.Reference.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Patch
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Motion.Factor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Locate the translated quadratic potential among the existing length charts. -/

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

def length (t σ : ℝ) (c y : Point 2) :=
  t + log (Motion.D σ (exp (-t) • (y+c)))

def field (F : Frame) (L t σ : ℝ) (c : Point 2) :=
  F.source (fun y => cut L (y+c)) (length t σ c)

theorem length_eq (t σ : ℝ) (c y : Point 2) :
    length t σ c y = Motion.lengthLog t σ 0 0 (y+c) := by
  have he : Source.quadratic 0 = 0 := by simp [Motion.quadratic_dot]
  have hu : Motion.U σ 0 0 = 1 := by simp [Motion.U,Motion.D,Motion.Q,he]
  simp only [length,Motion.lengthLog,hu,log_one,add_zero,mul_one,smul_zero,exp_neg]

theorem field_eq (F : Frame) (L t σ : ℝ) (c y : Point 2) :
    field F L t σ c y = F.source (cut L) (Motion.lengthLog t σ 0 0) (y+c) := by
  rw [field,Frame.source,Frame.source,length_eq]

theorem units (hm : 1 ≤ m) (ht : t ∈ Icc (0:ℝ) 1)
    (hs : σ ∈ Icc (exp (-m)) (exp m)) :
    Units t σ 0 0 (exp (2*m)) := by
  have hp := (exp_pos _).trans_le hs.1
  have he : Source.quadratic 0 = 0 := by simp [Motion.quadratic_dot]
  have hu : Motion.U σ 0 0 = 1 := by simp [Motion.U,Motion.D,Motion.Q,he]
  have hc : Motion.chartScale t σ 0 = exp t / √σ := by
    simp [Motion.chartScale,Motion.shiftTime,Motion.D,Motion.Q,he]
  have hl : 1 ≤ exp m := one_le_exp (zero_le_one.trans hm)
  have hb : exp m ≤ exp (2*m) := exp_le_exp.mpr (by linarith only [hm])
  have hx : σ⁻¹ ≤ exp m := by
    rw [← inv_inv (exp m),inv_le_inv₀ hp (by positivity),← exp_neg]
    exact hs.1
  have hy : √σ ≤ exp m :=
    sqrt_le_iff.mpr ⟨(exp_pos _).le,hs.2.trans (by nlinarith only [hl])⟩
  have hz : (√σ)⁻¹ ≤ exp m := by
    rw [← sqrt_inv]
    exact sqrt_le_iff.mpr ⟨(exp_pos _).le,hx.trans (by nlinarith only [hl])⟩
  have hi := exp_le_exp.mpr (ht.2.trans hm)
  have hj : (exp t)⁻¹ ≤ exp m := by rw [← exp_neg,exp_le_exp]; linarith only [ht.1,hm]
  refine ⟨hl.trans hb,⟨le_rfl,zero_le_one⟩,by rw [norm_zero]; positivity,hp,hs.2.trans hb,
    hx.trans hb,by rw [hu,mul_one]; exact hi.trans hb,by rw [hu,mul_one]; exact hj.trans hb,?_,?_⟩
  · rw [hc,div_eq_mul_inv,two_mul,exp_add]
    exact mul_le_mul hi hz (by positivity) (exp_pos _).le
  rw [hc,inv_div,div_eq_mul_inv,two_mul,exp_add]
  exact mul_le_mul hy hj (by positivity) (exp_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
