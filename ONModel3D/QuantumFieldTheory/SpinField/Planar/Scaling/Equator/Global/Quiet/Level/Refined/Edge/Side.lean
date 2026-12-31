module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Power
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Chart.Unit
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Corner.Thin.Uniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Keep the same power when comparing openings on either side of a straight line. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Corner Corner.Thin
open Set
open Arm.Slot.Step.Jump
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Geometry.Pulse
open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse
open PulseWord.Algebra
open UniqueCFT.Modular UniqueCFT.Modular.Inclusion
open scoped ENNReal ComplexConjugate

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {a w W h r c : ℝ} {A B : Set ℂ}

open Filter Loop.Time MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Notch (opening)
open scoped Topology

variable {t : ℕ → ℝ} {V : Filter Light.Index} {f : Profile} {x y b d C : ℝ}

variable {m ε : ℝ}

theorem sides_rate [TopologicalSpace.SeparableSpace H] (q : Lower.Source G t V) (p : RateBoxes G)
    (ha : 0 < a) (hb : a < b) (hc : 0 < c) (hε : 0 < ε) :
    ∀ᶠ h in 𝓝[>] (0:ℝ), ∀ (x : ℝ) (A B : Set ℂ), IsOpen A → IsOpen B →
      (∀ z ∈ A, |z.re-x| < a ∧ |z.im| < c*h) →
      (∀ z ∈ B, b < |z.re-x| ∧ |z.im| < c*h) → Sides G A B (ENNReal.ofReal (ε*rate h)) := by
  let m := (b-a)/16
  have hm : 0 < m := div_pos (sub_pos.mpr hb) (by norm_num)
  let e := 3*c^2/m
  have he : 0 < e := by unfold e; positivity
  have ha₁ := p (w := a+10*m) (W := a+12*m) (by positivity) (by linarith only [hm]) he (half_pos hε)
  have ha₂ := p (w := a+3*m) (W := a+5*m) (by positivity) (by linarith only [hm]) he (half_pos hε)
  filter_upwards [self_mem_nhdsWithin,ha₁,ha₂,
    mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds (div_pos hm hc))] with h hh h₁ h₂ hh'
  intro x A B ho hp hA hB
  have hpos : 0 < h := hh
  have hrate := rate_pos hpos
  have hch : 0 < c*h := mul_pos hc hpos
  have d : Margin a m (c*h) (c*h/m) :=
    ⟨ha,hm,div_pos hch hm,(div_lt_one hm).mpr ((lt_div_iff₀' hc).mp hh'),(div_mul_cancel₀ _ hm.ne').symm⟩
  have ht : Continuous (fun z : ℂ => z+(x:ℂ)) := continuous_id.add continuous_const
  refine Sides.offset q.motion q.unit x ho hp
    ((d.sides q (ho.preimage ht) (hp.preimage ht) ?_ ?_).increase ?_)
  · intro z hz
    simpa using hA (z+(x:ℂ)) hz
  · intro z hz
    rw [show a+16*m = b by unfold m; ring]
    simpa using and_comm.mp (hB (z+(x:ℂ)) hz)
  · rw [show c*h/m * (3*(c*h)) = e*h^2 by unfold e; ring]
    refine (add_le_add h₁ h₂).trans_eq ?_
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),← add_mul,add_halves]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
