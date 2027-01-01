module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Shift.Difference
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Bound the constant subtraction by the normalized partition series. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Critical NonGaussian MeasureTheory Stress.Fixed Real Set
open Equator.Quiet.Profile.Insertion (Frame cut cut_zero cut_one cut_compact cut_mem cut_smooth)
open Equator.Quiet.Profile (codim gain gain_pos)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Expansion (Series)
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


theorem from_series {f : ℝ → ℝ} (h : Series K f)
    (hp : 0 ≤ p) (hK : K ≤ C) : Controlled C p f := by
  have hc := h.nonneg.trans hK
  intro t ht
  refine ⟨_,h.mono (hK.trans (le_mul_of_one_le_right hc
    (one_le_rpow_of_pos_of_le_one_of_nonpos ht.1 ht.2 (neg_nonpos.mpr hp)))),?_⟩
  intro x _
  rw [sub_self,abs_zero]
  exact mul_nonneg hc ht.1.le

theorem plain_bound (h : Offset.Setup F Y w M a q₀ p C l H R (input w b) Ω (input w d))
    (hσ : Y.σ ∈ Ioc (0:ℝ) 1) (hv : v ∈ Icc w.v w.u) (hv' : v ∈ Ioc (0:ℝ) 1)
    (hl : v^3 ≤ l) (hj : ∀ z, |J z| ≤ 1) (i : Fin 3) :
    Controlled (cost R v Y.σ + 4*R*cost R v Y.σ) (exponent Y.σ)
      (plain F w a Ω J i v b d) := by
  let X := reading F (widen w v) a (input w b) Ω J i - reading F w a (input w b) Ω J i
  obtain ⟨hs,ht⟩ := h.rates hv hj i (false,false)
  have hm := h.patch.square_normalized rfl
  have hr := h.threshold_one
  have hu := hv'.1
  have hz := hσ.1
  have hx : |X| ≤ cost R v Y.σ := by
    have hp := h.patch
    have ho := zero_lt_one.trans_le
      (Frame.mass_one Y.P.free hp.smooth hp.base.toCompactSource hp.base.nonneg)
    have hw := ht 0 ⟨le_rfl,by norm_num⟩
    rw [Offset.gap,unmarked,unmarked,partition,zero_div,affine,zero_smul,add_zero,
      div_self (pow_ne_zero 2 ho.ne'),mul_one] at hw
    exact hw.trans (mul_le_mul_of_nonneg_left
      (rpow_le_rpow_of_exponent_ge hu hv'.2 (by linarith only [hz])) (by positivity))
  refine control_sub (controlled hσ hv' hl hs ht)
    (from_series (hm.scale X) (by unfold exponent; positivity) ?_)
  rw [mul_comm (4*R)]
  exact mul_le_mul hx (mul_le_mul_of_nonneg_left h.mass (by norm_num))
    (by positivity) ((abs_nonneg _).trans hx)

end Shift
end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
