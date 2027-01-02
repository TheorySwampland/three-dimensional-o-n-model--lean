module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Uniform
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Enclose
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Surcharge
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior.Window
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Read the response of every legal sparse graph in the moving window. The enclosing radius costs three powers and the gaps at most one power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior

open Network Network.Flow Filter MeasureTheory
open Network.Flow.Room (Enclosure octave_bounds)
open Network.Volume (Space)
open Acceleration.Start.Local (region region_measurable)
open Acceleration.Support (Fiber)
open Shield.Frontier.Letter.Activation.Record
open QFTInfra.Foundation (Point)
open scoped Classical Topology

variable {κ J : Type} [CommRing J] [Algebra ℝ J] {F G : Frame κ}
    {R X : Finset Site} {r c : ℝ} {m n : ℕ} {I : Flow.Family → Point 2 → J}
    {μ : Module.Dual ℝ J}

set_option maxHeartbeats 1100000

variable {η a : Wide}

theorem Decays.window (h : Decays F G η c I μ)
    (hf : 2 ≤ F.protect) (hp : G.period = F.period) (hl : G.long = F.long)
    (he : G.protect = F.protect) (hr : 0 < r) (hu : r/2 ≤ 1)
    (ha : η.val ≤ a.val) :
    ∃ L B : ℝ, 0 < L ∧ 0 ≤ B ∧ ∀ m : ℕ, 1 ≤ m → ∀ R ⊆ box m, η.val * gapCost G R.card ≤ 1 →
      ∀ w : Fiber G (r/2) r R, ∀ y : Space, L*m ≤ ‖y‖ →
        Acceleration.Start.Transfer.amount c w.val * ‖μ (I w.val (WithLp.ofLp y))‖ ≤
          B*m^4 * Slot.price G a.val w.val * (‖y‖⁻¹)^6 := by
  obtain ⟨L,B,hL,hB,hI⟩ := h
  have hf₀ := (by norm_num : (0:ℝ) < 2).trans_le hf
  have hd := reach_pos hf₀ hr
  refine ⟨L*reachFactor F r,B * Real.exp 1 * (reachFactor F r)^4,mul_pos hL hd,
    by positivity,fun m hm R hR hcard w y hy => ?_⟩
  obtain ⟨q,hq,hq₂,hq',hW⟩ := sparse_shell hf₀ hp hl he hr hm
  have hy' : L*q.2.val ≤ QFTInfra.Foundation.radius (WithLp.ofLp y) := by
    rw [← Far.norm_coordinate]
    exact (mul_le_mul_of_nonneg_left hq' hL.le).trans ((mul_assoc ..).symm.le.trans hy)
  have hx := hI (hW R hR w) hq (WithLp.ofLp y) hy'
  rw [← Far.norm_coordinate] at hx
  have ht := initial_price hf (hW R hR w) (one_le_two.trans (hf.trans_eq he.symm)) hu
    w.property hq₂ (ratios hp hl) ha
  have hw := Slot.price_pos G a.val w.val
  have hc := ht.trans (mul_le_mul_of_nonneg_right (opening_price hcard le_rfl hq₂) hw.le)
  rw [Real.norm_eq_abs]
  refine hx.trans ?_
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hc (pow_pos q.2.property 3).le) (by positivity)) hB).trans ?_
  calc
    _ = B * Real.exp 1 * q.2.val^4 * Slot.price G a.val w.val * (‖y‖⁻¹)^6 := by ring
    _ ≤ B * Real.exp 1 * (reachFactor F r * m)^4 * Slot.price G a.val w.val * (‖y‖⁻¹)^6 := by
      gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Interior.Exterior
end
