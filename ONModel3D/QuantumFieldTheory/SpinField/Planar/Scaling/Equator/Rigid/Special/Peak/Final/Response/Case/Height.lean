module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Amount
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Chart.Length
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Visit.Deep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Trimmed.Gate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Source.Parameter.Definition
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Recover the support heights for normalized, physical, and shortened
windows. -/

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


theorem ordinary (h : Shape 1 ρ L c Ω) (hd : Range 1 ρ L c x M) (w : Window) :
    Height w c (allowance L) Ω := by
  refine ⟨allowance_one hd.size,fun y _ => ?_,fun y z _ _ hz => ?_⟩
  · have hh := h.growth hd y
    have hl := (h.length_bound hd y).1
    rw [Chart.lengths] at hh hl
    have hr := log_nonpos hd.unit.1.le hd.unit.2
    constructor <;> linarith only [hl,hh,hr]
  have hs := h.smooth z y hz
  rw [div_one] at hs
  exact hs.trans (mul_le_mul_of_nonneg_right (by norm_num) (rpow_nonneg dist_nonneg _))

theorem original (h : Shape B ρ L c Ω) (hd : Range B ρ L c x M) (hb : 1 ≤ B)
    (w : Window) :
    Height w (B • c) (allowance (B*L)) Ω := by
  have hp := hd.positive
  have hh := hd.size
  refine ⟨allowance_one (one_le_mul_of_one_le_of_one_le hb hd.size),
    fun y _ => ?_,fun y z _ _ hz => ?_⟩
  · have h₁ := (abs_le.mp (h.local_height hp (B⁻¹ • y))).1
    rw [Unit.lengths,smul_inv_smul₀ hp.ne'] at h₁
    have h₂ := log_nonneg hb
    have h₃ := log_nonpos hd.unit.1.le hd.unit.2
    have h₄ := log_nonneg (contour_one L (B⁻¹ • y-c))
    have h₅ := log_le_log (pow_pos (depth_pos (B⁻¹ • y-c)) 2) (contour_lower hh (B⁻¹ • y-c))
    rw [log_pow,Nat.cast_ofNat,log_mul (by positivity)
      (zero_lt_one.trans_le (contour_one ..)).ne'] at h₅
    have h₆ : depth (y-B • c) ≤ B*depth (B⁻¹ • y-c) := by
      unfold depth
      have hn := norm_smul B (B⁻¹ • y-c)
      rw [Real.norm_eq_abs,abs_of_pos hp,smul_sub,smul_inv_smul₀ hp.ne'] at hn
      rw [mul_add,mul_one,← hn]
      exact add_le_add hb le_rfl
    have h₇ := log_le_log (depth_pos _) h₆
    rw [log_mul hp.ne' (depth_pos _).ne'] at h₇
    have he : allowance (B*L) = exp 1 * (B^2*(8*L^2)) := by unfold allowance; ring
    rw [he,log_mul (exp_pos _).ne' (by positivity),log_exp,
      log_mul (by positivity) (by positivity),log_pow,Nat.cast_ofNat]
    constructor <;> linarith only [h₁,h₂,h₃,h₄,h₅,h₇]
  exact (h.smooth z y (hz.trans hb)).trans (mul_le_mul (by norm_num)
    (rpow_le_rpow (div_nonneg dist_nonneg hp.le) (div_le_self dist_nonneg hb) (by norm_num))
    (by positivity) (by norm_num))

def shortCost (ℓ : ℝ) := exp 10 * (5*ℓ)^2

theorem shortCost_one (he : 1 ≤ ℓ) : 1 ≤ shortCost ℓ :=
  one_le_mul_of_one_le_of_one_le (one_le_exp (by norm_num))
    (one_le_pow₀ (one_le_mul_of_one_le_of_one_le (by norm_num) he))

theorem local_height (he : 1 ≤ ℓ) (h : ShortShape B ℓ Ω) (hb : 1 ≤ B) (w : Window) :
    Height (shrink w ℓ) 0 (shortCost ℓ) Ω := by
  have hp := zero_lt_one.trans_le he
  refine ⟨shortCost_one he,fun y hy => ?_,fun y z hy hz hh => ?_⟩
  · change ‖y‖ ≤ 4*ℓ at hy
    have hl := (abs_le.mp (h.1 y hy)).1
    have hh := log_nonneg hb
    have ht := log_le_log (depth_pos y) (show depth y ≤ 5*ℓ by unfold depth; linarith)
    rw [sub_zero,shortCost,log_mul (exp_pos _).ne' (by positivity),log_exp,log_pow,
      Nat.cast_ofNat]
    constructor <;> linarith
  exact (h.2 z y hz hy (hh.trans hb)).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (div_nonneg dist_nonneg (zero_le_one.trans hb)) (div_le_self dist_nonneg hb)
      (by norm_num)) (by norm_num))

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
