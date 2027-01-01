module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Response.Profile.Order
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Pass from trial estimates to all positive arcs of the actual smooth
reader at a reference field. -/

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


theorem arcCost_nonneg (n : ℕ) (h : 1 ≤ U) : 0 ≤ arcCost n U := by
  have hu := zero_le_one.trans h
  unfold arcCost toll
  positivity

theorem arcCost_bound (n : ℕ) (h : 1 ≤ U) :
    arcCost n U ≤ 200000 * U^(40*(index n+4)) := by
  have hi : 0 ≤ index n + 4 := by unfold index; positivity
  have hm := rpow_le_rpow (pow_nonneg (zero_le_one.trans h) _)
    (pow_le_pow_right₀ h (by norm_num : 32 ≤ 40)) hi
  rw [rpow_mul (zero_le_one.trans h),show U^(40:ℝ) = U^(40:ℕ) by norm_cast]
  unfold arcCost toll
  linarith only [hm]

theorem frame_bound (hp : Packet F Y w M a q₀ p C l) : IsBoundedObservable F.A := by
  have hl := (exp_pos _).trans_le hp.range
  have hs := hp.common.choose_spec.1.ready.small
  exact (hp.slice.chain Y.T l ⟨le_rfl,by linarith only [hs]⟩ l
    ⟨le_rfl,by linarith only [hl]⟩).prepared.scalar.bounded

theorem Allowance.arcs (h : Allowance F Y w a M p C K D E₀ U α n)
    (hp : Packet F Y w M a q₀ p C l) (hq : q₀ ≤ 1/8)
    (hh : Height w c Z Ω) (hc : Continuous Ω)
    (hs : ∀ R ≥ U, Length F w Ω M p R) (ht : Ends F w a Ω L c x U E₀ α)
    (hj : Suitable F 1 c J) (i : Fin 3) :
    Arcs w L c x (start F w Ω hc h.optic.free) (reader F w a Ω J i) F
      (4*Y.P.C^2) (power n Y.η α) (arcCost n U) := by
  have hρ := h.ready.2.2.1
  have hA := (frame_bound hp)
  have hf := zero_lt_one.trans_le hp.test
  have hb := input_start F w Ω hc h.optic.free hf hp.edge
  refine ⟨smooth hρ hA hf _ _ _ _,arcCost_nonneg _ h.resources.inner.one,
    power_pos _ Y.small.1 h.decay,?_,?_,?_⟩
  · intro d hd
    rw [hb]
    exact (hh.patch h.optic hc hp.test h.ready hd).square_normalized rfl
  · rw [hb]
    have ha := (hh.sources h.optic hc hp.test).1
    exact zero_lt_one.trans_le
      (Frame.mass_one h.optic.free hρ ha.toCompactSource ha.nonneg)
  intro d hd
  refine control hρ hA hf rfl ?_ ?_
  · rw [hb]
    exact h.basic hp hh hc hs ht hj hd _
  intro e he
  unfold roll term
  rw [hb]
  exact h.marked hp hh hc hs ht hj hd hq _ e he

end Parameter

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
end
