module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Norm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Absolute
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Origin.Unit

/-! A single radius controls the full labelled reverse history and all of its restrictions to smaller regions, including the empty one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Finset Network Network.Flow Filter
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (Source drop width_lower)
open Precision
open Precision.Seed (Bare Mark Inputs)
open scoped Classical Topology

variable {κ V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {F : Frame κ} {η θ : Wide} {u r B : ℝ} {X : Finset Site}
    (D : ∀ Y : Finset Site, Bare F u r Y η θ B) (S : Source F u r θ V)
    (P : Inputs V (N (Mark F u r X))) (v : V)

variable {A : Type} [Fintype A]
    (J : Site → A → V →L[ℝ] Space F (r/2) r {0})
    (U W : Site → A → Space F (r/2) r {0}) (t : ℝ) (c : ↥X → A)

open Activation.Route.Trace (Quiet)
variable {K C L : ℝ}

def localRows (Y : Finset Site) (c : ↥Y → A) :=
  (marked (D Y)).reverse (labelledSource S v J U W t c)

def wordRate (η θ : Wide) (B L : ℝ) :=
  let d := Acceleration.Start.factor B (θ.val-η.val)
  2 * (2 * (Real.exp (4*d) * (max B (max 1 L))^2 * (2*d)))

theorem word_small (η θ : Wide) (B L : ℝ) :
    ∀ᶠ t in 𝓝 (0 : ℝ), wordRate η θ B L * |t| ≤ 1/2 := by
  have h : Tendsto (fun t : ℝ => wordRate η θ B L * |t|) (𝓝 0) (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using
      ((continuous_abs.tendsto (0:ℝ)).const_mul (wordRate η θ B L))
  exact h.eventually (ge_mem_nhds (by norm_num : (0:ℝ) < 1/2))

theorem all_rows (h : Seed.Rows S J U W K C t)
    (hb : Seed.allowance θ (K+C) ≤ B) (hv : ‖v‖ ≤ L * ‖t‖)
    (hs : wordRate η θ B L * |t| ≤ 1/2) (ht : t ≠ 0)
    (hq : Quiet (marked (D ∅)) (nullMark F u r)) :
    Summable fun n => ‖t^n • localRows D S v J U W t X c n‖ := by
  rcases X.eq_empty_or_nonempty with hX|hX
  · subst X
    refine summable_of_ne_finset_zero (s := {0}) ?_
    intro n hn
    have hp : 0 < n := Nat.pos_of_ne_zero (fun he => hn (mem_singleton.mpr he))
    rw [localRows,hq.reverse (null_input (D ∅) S v J U W t c)
      (null_succ S v J U W t c) hp,smul_zero,norm_zero]
  refine summable_reverse (marked (D X)) ((D X).one.trans (le_max_left B (max 1 L))) ?_ hs
  exact labelled_bound S v J U W t c h hX ht hv (hb.trans (le_max_left ..)) (le_max_right ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
