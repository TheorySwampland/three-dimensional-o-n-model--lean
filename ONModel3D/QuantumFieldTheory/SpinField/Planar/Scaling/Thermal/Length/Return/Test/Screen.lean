module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Signed.Band
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.General
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Probe.Screen

/-! One fixed cutoff suffices for all later meshes because the stack
geometry does not depend on the active temperature. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test

open Collision Filter
open Collision.Projection (band probeSites sites_region)
open Collision.Ring (Stack)
open NonGaussian.Harmonic.Spatial (point)
open Replica.Free (Legs)
open Collision.Probe (Ends heightAt build_screen)

variable {ν : Path} {z : UnitFn} {Γ : Ring.Gauge} {R δ : ℝ} {Q : BudgetAt ν z Γ} {S : Stack}
    {W : Peak.Windows} {hδ : 0 < δ}

theorem screen_at (hf : FitsAt Q (band W R hδ) S) (hr : 10 ≤ R) (k : ℕ) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ {P N : Legs}, Ends W R c n k P N →
      Ring.ScreenAt n S.radius S.zone (fun _ => W.r) P N (probeSites W n : Set Site)
        (heightAt W Γ) Γ := by
  obtain ⟨c,_,hc⟩ := hf.room
  have hle : 16*c ≤ W.r := hc.width.trans (min_le_left W.r δ)
  have hsmall : c ≤ W.r := by linarith only [hle,hc.pos]
  refine ⟨c,hc.pos,?_⟩
  filter_upwards [sites_region W] with n hw P N he
  refine build_screen (Γ := Γ) (S := S) (b := fun _ => W.r) he hr hsmall hw (fun _ _ => rfl)
    (fun _ _ => by linarith only [hr,W.small]) ?_ ?_ ?_
  · intro l hl j y hy
    obtain ⟨e,hl'⟩ := he.pos l hl
    exact (le_max_right _ _).trans (hf.away_at hc (.inr hl') j y hy)
  · intro l hl j y hy
    linarith only [W.pos, Signed.remote_away_at hf (he.neg l hl) j hy]
  · intro i hi j y hy
    have hx := hw i hi
    have hb : point n i ∈ (band W R hδ).set := by
      change dist (point n i) W.g ≤ 2*W.r at hx
      exact Or.inl (Metric.mem_closedBall.mpr (by linarith only [hx,W.pos]))
    exact max_le ((hf.safe j).apart _ hb y hy) (by linarith only [W.pos,Signed.probe_away_at hf hx j hy])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Test
