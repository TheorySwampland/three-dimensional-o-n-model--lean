module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Surface.Adapt
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Optic.Room
import Mathlib.Tactic.Linarith

/-! Choose a fixed receiving ball and mesh for all terminal scales and all shifts. The mesh also pays the cutoff imposed by the moving grid. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart

open Finset Network Network.Flow
open Spherical
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Acceleration.Support (Fiber Carrier)
open scoped Classical

variable {κ : Type} {F G : Frame κ} {M : Model F}
    {z : Spherical.Atlas.Space} {hz : ‖z‖ = 1}
    {A B D u r : ℝ} {n : ℕ} {X V W : Finset Site} {ρ : Spacing}

open Activation.Record.Arc
open Real (exp)

variable {I Z : Type} {a θ : Wide} {c : ℝ}
open Filter Critical
open Network.Flow.Mark (Book)
open scoped Topology
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {η μ : Wide}
    {Q : FieldLaw 2} {b : Book κ} {C Δ : ℝ}

open Precision.Circuit.Prune

theorem terminal (h : Seed.Cap.Occupied.Quote.Ready l b Q Δ C A η M)
    (h₁ : G.period = F.period) (h₂ : G.long = F.long)
    (hp : 64*M.guard*F.period ≤ G.protect) (hc : M.cost ≤ G.cost)
    (hη : η.val ≤ μ.val/2) (H : ℝ) :
    ∃ (n : ℕ) (w : ℝ), 0 < n ∧ 0 < w ∧ w < 1/2 ∧ M.radius*(1/(n:ℝ)) ≤ 1 ∧
      (1+16*H)*(1/(n:ℝ)) ≤ 1 ∧ Optic.Fits M G w n ∧
      ∀ a θ : Wide, a.val ≤ (lastFee μ).val → μ.val ≤ θ.val →
        Budget M G n (Slot.scale F 0) a θ l.a := by
  obtain ⟨n,hn⟩ := exists_nat_gt (max 24 (1+16*H))
  have hn₁ := (le_max_left ..).trans_lt hn
  have hn₂ := (le_max_right ..).trans_lt hn
  have hn₀ : (0:ℝ) < n := by linarith only [hn₁]
  have hw : 1/(n:ℝ) < 1/2 := one_div_lt_one_div_of_lt (by norm_num) (by linarith only [hn₁])
  have hg := le_mul_of_one_le_right
    (mul_nonneg (by norm_num : (0:ℝ) ≤ 64) (zero_le_one.trans M.guard_pos)) F.period_gt.le
  have hr : Optic.Fits M G (1/(n:ℝ)) n := by
    refine Optic.room h₁ h₂ (by linarith only [hg,hp,M.guard_pos])
      (Nat.cast_pos.mp hn₀) hw ?_
    rw [h.radius,← add_div,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by norm_num) hn₀.le
  refine ⟨n,1/(n:ℝ),hr.positive,one_div_pos.mpr hn₀,hw,?_,?_,hr,?_⟩
  · rw [h.radius,← mul_div_assoc,mul_one,div_le_one hn₀]
    exact hn₁.le
  · rw [← mul_div_assoc,mul_one,div_le_one hn₀]
    exact hn₂.le
  intro a θ ha hθ
  change a.val ≤ μ.val/32768 at ha
  refine Budget.of_mark h.mark_eq hc hr.ratio.symm
    (one_div_le_one_div_of_le (by norm_num) (by linarith only [hn₁])) ?_
    (by linarith only [ha,hθ]) (by linarith only [ha,hθ,hη,μ.nonneg])
  rw [Optic.unit_scale,← mul_div_assoc,mul_one,div_le_one hn₀]
  linarith only [hn₁]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Chart
end
