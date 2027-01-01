module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Shift.Price
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The coefficient price on the finite physical window also controls
every weighted magnetic endpoint after one extra radius factor. -/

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

open Moment.Offset (widen)
namespace Shift

variable {J₁ : Site → ℝ} {b : State w} {σ : ℝ}


theorem multiplier_bound (hd : Accept w L c x d) (hj : ∀ z, |J z| ≤ 1)
    (hr : 1 ≤ R) (hl : 4*w.L ≤ R) (e : Mode) (z : Site) :
    |(2*R)⁻¹ * multiplier F w J d e z| ≤ 1 := by
  have hp := zero_lt_one.trans_le hr
  have hu : |if e.1 then slope F w d 0 else (1:ℝ)| ≤ 1 := by
    split
    · simpa only [Frame.position_zero,depth,norm_zero,add_zero,one_rpow] using hd.slope_bound F 0
    exact abs_one.le
  have hv : |if e.2 then slope F w d z else (1:ℝ)| ≤ 2*R := by
    split
    · let y := pin w (F.position z)
      have hy : ‖y.val‖ ≤ extent w := by
        simpa only [Metric.mem_closedBall,dist_zero_right] using y.property
      refine (hd.charge y).trans ((rpow_le_rpow_of_exponent_le (depth_one y.val)
        (by norm_num : (1/16:ℝ) ≤ 1)).trans ?_)
      rw [rpow_one,depth]
      linarith only [hy.trans (max_le hr hl),hr]
    rw [abs_one]
    linarith only [hr]
  rw [abs_mul,abs_of_pos (by positivity : 0 < (2*R)⁻¹),inv_mul_le_iff₀ (by positivity),
    mul_one,multiplier,abs_mul,abs_mul]
  exact (mul_le_of_le_one_left (abs_nonneg _)
    ((mul_le_of_le_one_right (abs_nonneg _) hu).trans (hj z))).trans hv

theorem gap_scale (c : ℝ) (e : Mode) :
    Offset.gap F w a f Ω g (fun z => c*J z) i v e t =
      c * Offset.gap F w a f Ω g J i v e t := by
  simp only [Offset.gap,Endpoint.read,mul_assoc c,← Finset.mul_sum,← mul_sub]

theorem shifted (h : Offset.Setup F Y w M a q₀ p C l H R f Ω (input w d))
    (hσ : Y.σ ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc w.v w.u) (hv' : v ∈ Ioc (0:ℝ) 1)
    (hl : v^3 ≤ l) (hd : Accept w L c x d) (hj : ∀ z, |J z| ≤ 1)
    (e : Mode) (i : Fin 3) :
    Controlled (2*R*cost R v Y.σ) (exponent Y.σ)
      (Offset.gap F w a f Ω (input w d) (multiplier F w J d e) i v e) := by
  have hr := h.threshold_one
  have hp := zero_lt_one.trans_le hr
  let W := multiplier F w J d e
  obtain ⟨hs,ht⟩ := h.rates hv (J := fun z => (2*R)⁻¹ * W z)
    (multiplier_bound hd hj hr h.higher e) i e
  have he := scaled (controlled hσ hv' hl hs ht) (2*R)
  simpa only [gap_scale,abs_of_pos (by positivity : 0 < 2*R),mul_inv_cancel_left₀
    (by positivity : 2*R ≠ 0)] using he

end Shift
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
