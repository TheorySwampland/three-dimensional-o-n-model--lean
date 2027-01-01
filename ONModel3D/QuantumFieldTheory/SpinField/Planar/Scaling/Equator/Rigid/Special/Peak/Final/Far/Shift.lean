module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Far.Smooth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A bounded center displacement changes the admissible logarithmic interval by an absolute factor. -/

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

theorem span (hy : ‖y‖ ≤ R) : |length t σ c y| ≤ 8 * log R := by
  have hr := h.rates.1
  have hp := zero_lt_one.trans_le h.big
  have hl := log_le_log (zero_lt_one.trans_le (Lattice.lengthCost_one h.pass.one)) h.price.1
  have hd := log_le_log (by positivity : 0 < 1+‖y+c‖)
    (by linarith only [hr,hy,h.center,norm_add_le y c] : 1+‖y+c‖ ≤ 2*R)
  rw [log_mul two_pos.ne' hp.ne'] at hd
  have hb := log_le_log two_pos (by linarith only [hr] : 2 ≤ R)
  rw [length_eq]
  linarith only [h.pass.logarithm (y+c),hl,hd,hb,log_nonneg h.big]

theorem correction (hz : ‖F.position z‖ = R) (hd : 0 < a) (hε : 0 < ε)
    (hm : 8*log R ≤ M/2) (hs : 0 ≤ U)
    (hc : ∀ r : ℝ, |r| ≤ M/2 →
      |F.coefficient 1 r| ≤ U*a*exp ((ε/8)*|r|)) :
    ∀ j ∈ ({0,z} : Finset Site), |F.correction 1 j (length t σ c)/a| ≤ U*R^ε := by
  intro j hj
  have hr := zero_lt_one.trans_le h.big
  have hi : ‖F.position j‖ ≤ R := by
    simp only [Finset.mem_insert,Finset.mem_singleton] at hj
    rcases hj with rfl|rfl
    · rw [Frame.position_zero,norm_zero]; exact hr.le
    exact hz.le
  have he := h.span hi
  have ht := exp_le_exp.mpr (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ε/8))
  rw [show ε/8*(8*log R) = log R*ε by ring,← rpow_def_of_pos hr] at ht
  rw [abs_div,abs_of_pos hd,div_le_iff₀ hd]
  exact (hc _ (he.trans hm)).trans ((mul_le_mul_of_nonneg_left ht
    (mul_nonneg hs hd.le)).trans_eq (by ring))

end Chart

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Far
end
