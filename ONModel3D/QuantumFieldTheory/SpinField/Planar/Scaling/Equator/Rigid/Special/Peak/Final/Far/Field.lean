module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Chart
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The translated source stays uniformly bounded even when its total mass grows. -/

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

theorem length_nonneg (ht : 0 ≤ t) (hs : 0 ≤ σ) (c y : Point 2) :
    0 ≤ length t σ c y :=
  add_nonneg ht (log_nonneg (le_add_of_nonneg_right (Motion.Q_nonneg hs _)))

theorem positive (hν : IsFreeBoundaryState betaChi F.ν) (hb : scalePrice F.ν B)
    (hu : Units t σ 0 0 K) (ht : 0 ≤ t) (hl : 0 < L) (c : Point 2) :
    PositiveSource (field F L t σ c) (B^2) := by
  have hc : Continuous (fun r => gain F.ν F.t (exp r)) :=
    continuous_iff_continuousAt.mpr fun t => (Source.Insertion.gain_hasDerivAt_exp hν F.t t).continuousAt
  have hL : Continuous (length t σ c) := by
    rw [show length t σ c = Motion.lengthLog t σ 0 0 ∘ (fun x => x+c) from funext (length_eq t σ c)]
    exact (Lattice.length_smooth _ hu.positive.le _ _).continuous.comp (continuous_id.add continuous_const)
  have hw : Continuous (fun y => cut L (y+c)) :=
    (Equator.Quiet.Profile.Insertion.cut_smooth L).continuous.comp (continuous_id.add continuous_const)
  have he : HasCompactSupport (fun y => cut L (y+c)) :=
    (Equator.Quiet.Profile.Insertion.cut_compact hl).comp_homeomorph (Homeomorph.addRight c)
  have hf : Continuous (field F L t σ c) := hw.mul (hc.comp hL)
  have hm : HasCompactSupport (field F L t σ c) := he.mul_right
  refine ⟨⟨hf.integrable_of_hasCompactSupport hm,hm⟩,fun y => ?_⟩
  have hh := gain_pos (ν := F.ν) (t := F.t) (exp_pos (length t σ c y))
  refine ⟨mul_nonneg (cut_mem ..).1 hh.le,(mul_le_of_le_one_left hh.le (cut_mem ..).2).trans ?_⟩
  have hy := length_nonneg ht hu.positive.le c y
  have hi := hb.gain_le (y := 0) (C := 1) le_rfl
    (by simpa using one_le_exp hy) F.t
  simpa using hi

theorem translate (hc : ‖c‖ ≤ 2) (p : Point 2) :
    chartDecay (p+c) ≤ 3^(17/4:ℝ) * chartDecay p := by
  have he := norm_sub_le (p+c) c
  rw [add_sub_cancel_right] at he
  have hh : (1+‖p‖)/3 ≤ 1+‖p+c‖ := by linarith only [he,hc,norm_nonneg (p+c)]
  refine (rpow_le_rpow_of_nonpos (by positivity) hh (by norm_num : -(17/4:ℝ) ≤ 0)).trans_eq ?_
  rw [div_rpow (by positivity) (by norm_num),div_eq_mul_inv,
    ← rpow_neg (by norm_num : (0:ℝ) ≤ 3),neg_neg,mul_comm]
  rfl

theorem thin (hb : scalePrice F.ν B) (hu : Units t σ 0 0 K) (hc : ‖c‖ ≤ 2)
    (hs : sourcePrice B K * 3^(17/4:ℝ) ≤ H) :
    Band.Thin H (field F L t σ c) := by
  intro y
  rw [field_eq]
  refine (hu.field_le hb L (y+c)).trans
    ((mul_le_mul_of_nonneg_left (translate hc y) (Lattice.sourcePrice_pos hb.1 hu.one).le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hs (Lattice.chartDecay_pos _).le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
