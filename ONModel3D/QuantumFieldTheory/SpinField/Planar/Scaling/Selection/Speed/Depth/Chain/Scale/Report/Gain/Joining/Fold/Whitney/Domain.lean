module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Signal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Whitney.Time
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Recenter.Radius
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! The window chosen at the starting visit also controls all Taylor coordinates at the second visit. A spare quarter power keeps these coordinates inside the local comparison ball. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

open Filter Asymptotics Finset
open Meet (jet PositiveScale BoundedCoeff window)
open Meet (rate)
open Meet.Green (Controlled Slow rate_small slow_of_bound rate_pos)
open Meet.Trajectory (Growth Position layer)
open Meet.Resolvent (Sequence)
open Selection.Path (bounded_reindex)
open Selection.Path.Series (Family)
open Lag.Recenter (room included pay_radius)
open scoped Topology

variable {X E Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {l : Filter ℕ} {w : ℕ → ℝ} {k N : ℕ} {τ : ℕ → ℕ} {x z : ℕ → X}
    {i : ℕ → ℤ} {H : Family ℕ X X}
    {R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))}

theorem half_window (hw : PositiveScale l w) :
    window w =O[l] window (Lag.Recenter.radius w) := by
  refine IsBigO.of_bound 2 ?_
  filter_upwards [hw.large,(Lag.Recenter.positive hw).large] with s hs ht
  rw [Real.norm_of_nonneg (zero_le_one.trans hs),Real.norm_of_nonneg (zero_le_one.trans ht),
    Lag.Recenter.window_radius]
  linarith

omit [NormedSpace ℝ X] in
theorem room_fits (hw : PositiveScale l w) (hx : x =O[l] room w) :
    ∀ᶠ s in l, ‖x s‖ ≤ radius w s := by
  obtain ⟨C,hC,hb⟩ := hx.exists_pos
  have hu := (rate_small hw (by norm_num : (0:ℝ) < 1/10)).const_mul C
  filter_upwards [hb.bound,hw.pos,hw.large,
    hu.eventually_le_const (by simp : C*0 < 1),radius_pos hw] with s he hp hs hu hr
  rw [room,Real.norm_of_nonneg (rate_pos ..).le] at he
  have hl : room w s ≤ rate w (1/10) s * radius w s := by
    rw [room,rate,Lag.Recenter.window_radius,rate,radius,Actual.Residual.unit_power hp,
      Real.rpow_def_of_pos hp,← Real.exp_add,Real.exp_le_exp]
    unfold window at hs ⊢
    push_cast
    linarith only [hs]
  refine he.trans ((mul_le_mul_of_nonneg_left hl hC.le).trans ?_)
  rw [← mul_assoc]
  exact mul_le_of_le_one_left hr.le hu

def track (R : Family ℕ X (Sequence (X × (E →L[ℝ] ℝ)))) (τ : ℕ → ℕ) (i : ℕ → ℤ) :
    Family ℕ X X := fun s => argument R (τ s) (i s)

theorem track_control (hw : PositiveScale l w) (i : Position l w) (ht : Admissible l w τ)
    (hR : Growth l (fun s => layer (R s))) :
    Controlled l (Lag.Recenter.radius w) (track R τ i.val) := by
  have hu : Growth l (fun s => layer ((R ∘ τ) s)) := by
    intro n ε hε
    obtain ⟨C,hC,h⟩ := hR n ε hε
    exact ⟨C,hC,ht.visit.eventually h⟩
  obtain ⟨B,hB,hb⟩ := i.size
  have hi : ∀ᶠ s in l, ((i.val s).natAbs:ℝ) ≤ (B*2)*window (Lag.Recenter.radius w) s := by
    filter_upwards [hb] with s hs
    rw [Lag.Recenter.window_radius,mul_assoc]
    exact hs.trans (mul_le_mul_of_nonneg_left (by linarith) hB)
  let i' : Position l (Lag.Recenter.radius w) := ⟨i.val,B*2,by positivity,hi⟩
  exact Actual.Window.mild hu (Lag.Recenter.positive hw) i'

theorem track_zero (h₀ : ∀ s, R s 0 = 0) (τ : ℕ → ℕ) (i : ℕ → ℤ) (s : ℕ) :
    track R τ i s 0 = 0 :=
  Actual.Window.direction_zero h₀ (fun _ => i s) (τ s)

theorem track_bound (hw : PositiveScale l w) (i : Position l w) (ht : Admissible l w τ)
    (hR : Growth l (fun s => layer (R s))) (h₀ : ∀ s, R s 0 = 0)
    (hx : x =O[l] w) (k : ℕ) :
    jet (track R τ i.val) k x =O[l] room w :=
  (track_control hw i ht hR).small (Lag.Recenter.positive hw)
    (included hw hx) (track_zero h₀ τ i.val) k

theorem track_comp (hw : PositiveScale l w) (i : Position l w) (ht : Admissible l w τ)
    (hR : Growth l (fun s => layer (R s))) (h₀ : ∀ s, R s 0 = 0)
    (hx : x =O[l] w) {Q : Family ℕ X Y} (hq : Controlled l (Lag.Recenter.radius w) Q)
    (hk : 2*N ≤ k) :
    (fun s => jet Q k (jet (track R τ i.val) k x) s -
      jet (fun s => (Q s).comp (track R τ i.val s)) k x s) =O[l] fun s => w s ^ N :=
  ((track_control hw i ht hR).compose hq (Lag.Recenter.positive hw)
    (included hw hx) (track_zero h₀ τ i.val) k).trans (pay_radius hw N k hk)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney
end
