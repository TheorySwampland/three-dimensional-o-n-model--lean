module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Height
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Balance.Support
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A small exponential cost in the sampled length becomes a fixed small
power at each endpoint and one factor of the geometric budget overall. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open scoped Topology ContDiff

namespace Parameter

variable {F : Frame} {w : Window} {a u v K D α U A B C L M t s ρ : ℝ} {x y z c : Point 2}
    {Ω f g : Point 2 → ℝ} {n m j : ℕ} {ν : ProbabilityMeasure (SpinConfiguration 2)}

variable {W : Point 2 → ℝ}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {q : E → Point 2 → ℝ} {r : E}

variable {V : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}


open Equator.Quiet.Profile.Insertion (PositiveSource CompactSource Pricing)
open Source.Tail (Mixture Patch)
open Moment.Trial (SourceData)
open Source.Expansion (compact affine)

variable {d : State w} {H : ℝ}

open Moment.Trial (Length Resources)
open Moment.Endpoint (Mode Active Bound)
open Equator.Quiet.Profile (Primitive)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Interpolate (Controlled)

variable {G : Primitive.Control} {Y : Shell F.ν B G} {J : Site → ℝ}
  {p l R Z V q₀ M₀ E₀ : ℝ} {i : Fin 3} {e : Mode}

variable {Ω₀ : E → Point 2 → ℝ} {Q : ℝ} {hν : IsFreeBoundaryState betaChi F.ν}

variable {B₀ D₀ K₀ d₀ d₁ η ℓ δ ε : ℝ} {k : ℕ}


def slopeRate (n : ℕ) := min (1/32:ℝ) ((2*((n:ℝ)+1))⁻¹)

theorem slopeRate_pos (n : ℕ) : 0 < slopeRate n := by unfold slopeRate; positivity
theorem slopeRate_small (n : ℕ) : slopeRate n ≤ 1/32 := min_le_left ..

theorem slopeRate_mul (n : ℕ) : (n:ℝ) * slopeRate n * 2 ≤ 1 := by
  have ht := mul_le_mul_of_nonneg_left (show slopeRate n ≤ _ from min_le_right ..)
    (by positivity : 0 ≤ (n:ℝ))
  refine (mul_le_mul_of_nonneg_right ht (by norm_num : (0:ℝ) ≤ 2)).trans ?_
  rw [← div_eq_mul_inv,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith

theorem profile_pos (hr : ρ ∈ Ioc (0:ℝ) 1) (c x : Point 2) : 0 ≤ Balance.profile ρ c x :=
  add_nonneg (add_nonneg (neg_nonneg.mpr (log_nonpos hr.1.le hr.2))
    (log_nonneg (depth_one _))) (log_nonneg (depth_one _))

def wave (D ρ : ℝ) (c x : Point 2) (m : ℕ) :=
  D * exp (slopeRate m * (1+2*Balance.profile ρ c x))

theorem wave_one (hD : 1 ≤ D) (hr : ρ ∈ Ioc (0:ℝ) 1) (c x : Point 2) (m : ℕ) :
    1 ≤ wave D ρ c x m := by
  have hs := slopeRate_pos m
  have hu := profile_pos hr c x
  exact one_le_mul_of_one_le_of_one_le hD (one_le_exp (by positivity))

theorem wave_pow (hD : 1 ≤ D) (hr : ρ ∈ Ioc (0:ℝ) 1) (c x : Point 2) (m : ℕ) :
    wave D ρ c x m ^ m ≤ D^m * exp 1 * exp (Balance.profile ρ c x) := by
  have hd := zero_le_one.trans hD
  have hp := profile_pos hr c x
  rw [wave,mul_pow,← exp_natCast_mul,mul_assoc (D^m),← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (by positivity)
  linarith only [slopeRate_mul m,mul_le_mul_of_nonneg_right (slopeRate_mul m) hp]

theorem bound_length (h : Shape 1 ρ L c Ω) (hd : Range 1 ρ L c x d₀) (y : Point 2) :
    |Ω y| ≤ 1+2*Balance.profile ρ c x + 2*log (depth y) := by
  have ht := (h.length_bound hd y).2
  rw [Chart.lengths] at ht
  have hp : depth (y-c) ≤ depth y * depth c := by
    unfold depth
    linarith only [norm_sub_le y c,mul_nonneg (norm_nonneg y) (norm_nonneg c)]
  have he := log_le_log (depth_pos _) hp
  rw [log_mul (depth_pos _).ne' (depth_pos _).ne'] at he
  unfold Balance.profile
  linarith only [ht,he,log_nonpos hd.unit.1.le hd.unit.2,log_nonneg (depth_one x)]

theorem wave_drift (h : Shape 1 ρ L c Ω) (hd : Range 1 ρ L c x d₀)
    (hbound : DriftBound F a M D (slopeRate m) m) (hD : 1 ≤ D)
    (hm : ∀ y, ‖y‖ ≤ 4*w.L → |Ω y| ≤ M/2) :
    Drift F w a Ω m (wave D ρ c x m) := by
  intro y hy j hj hn
  refine (hbound _ (hm _ hy) _ hj hn).trans ?_
  rw [wave,mul_assoc,rpow_def_of_pos (depth_pos _),← exp_add]
  refine mul_le_mul_of_nonneg_left (exp_le_exp.mpr ?_) (zero_le_one.trans hD)
  linarith only [mul_le_mul_of_nonneg_left (bound_length h hd y) (slopeRate_pos m).le,
    mul_le_mul_of_nonneg_right (slopeRate_small m) (log_nonneg (depth_one y))]

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
