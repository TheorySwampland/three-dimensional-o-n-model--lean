module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Case.Weight
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Bounded lengths at short gates and at the moving aperture comparison
pay at most one additional power of the comparison radius. -/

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


theorem local_drift (hr : 1 ≤ R) (hD : 1 ≤ D)
    (hbound : DriftBound F a M D (slopeRate m) m)
    (hm : ∀ y, ‖y‖ ≤ 4*w.L → |Ω y| ≤ M/2 ∧ |Ω y| ≤ log R) :
    Drift F w a Ω m (D*R) := by
  intro y hy j hj hn
  have hv := hm y hy
  refine (hbound _ hv.1 _ hj hn).trans ?_
  have hd := zero_le_one.trans hD
  have hp := zero_le_one.trans hr
  refine le_trans ?_ (le_mul_of_one_le_right (mul_nonneg hd hp)
    (one_le_rpow (depth_one y) (by norm_num : (0:ℝ) ≤ 1/16)))
  exact mul_le_mul_of_nonneg_left ((exp_le_exp.mpr
    ((mul_le_of_le_one_left (abs_nonneg _) (show slopeRate m ≤ 1 by
      linarith only [slopeRate_small m])).trans hv.2)).trans_eq
      (exp_log (zero_lt_one.trans_le hr))) hd

theorem local_price (hr : 1 ≤ R) (hp : p ∈ Icc (0:ℝ) 1)
    (hm : ∀ y, ‖y‖ ≤ 4*w.L → |Ω y| ≤ M/2 ∧ |Ω y| ≤ log R) :
    Length F w Ω M p R := by
  constructor
  intro z hz _
  have hv := hm _ hz
  refine ⟨hv.1,?_⟩
  have hu : 2*p ≤ 12 := by linarith only [hp.2]
  refine (exp_le_exp.mpr ((mul_le_mul hu hv.2 (abs_nonneg _)
    (by norm_num : (0:ℝ) ≤ 12)))).trans_eq ?_
  rw [show (12:ℝ) = ((12:ℕ):ℝ) by norm_num, exp_natCast_mul,exp_log (zero_lt_one.trans_le hr)]

theorem short_value (h : ShortShape B ℓ Ω) (hb : B ∈ Icc (1:ℝ) 10)
    (hy : ‖y‖ ≤ 4*ℓ) : |Ω y| ≤ 20 := by
  have hh := abs_add_le (Ω y-log B) (log B)
  rw [sub_add_cancel,abs_of_nonneg (log_nonneg hb.1)] at hh
  linarith only [hh,h.1 y hy,log_le_sub_one_of_pos (zero_lt_one.trans_le hb.1),hb.2]

theorem short_lengths (h : ShortShape B ℓ Ω) (hb : B ∈ Icc (1:ℝ) 10)
    (hM : 40 ≤ M) (hR : exp 20 ≤ R) (w : Window) :
    ∀ y, ‖y‖ ≤ 4*(shrink w ℓ).L → |Ω y| ≤ M/2 ∧ |Ω y| ≤ log R := by
  intro y hy
  have hx := short_value h hb hy
  exact ⟨hx.trans (by linarith only [hM]),hx.trans
    ((le_log_iff_exp_le ((exp_pos _).trans_le hR)).mpr hR)⟩

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
