module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart.Column

/-! Strip the artificial cell label from a registered terminal test. Every label gives the same weighted coefficient provided that its physical germ is unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart

open Network Network.Flow
open Filter MeasureTheory Finset
open Letter.Period.Magnetic (N)
open Spherical Spherical.Projection
open Spherical.Atlas (Cell)
open Spherical.Mixed (Graph)
open Spherical.Projection.Registration (Model)
open Spherical.Pressure.Convolution.Raw.Surface (erase)
open Shield.Frontier.Letter
open Shield.Frontier.Letter.Activation.Record.Arc
open scoped Classical Topology

variable {κ I Z : Type} {F : Frame κ} {M : Model F} {n : ℕ}
    {η θ a b : Wide} {B : ℝ}
local notation "Y" => Cell n
local notation "V" => Surface.Chart M n
local notation "W" => Surface.State I Z M n
local notation "D" => 1/(n:ℝ)
local notation "U" => Surface.State (Cell n) Unit M n
set_option maxHeartbeats 1600000

open Activation (Label)
variable {R : Rows M n}

def test (s : Label I Z) (f : Table.Map W) : Table.Map V :=
  N.pre (Prod.mk s) (measurable_const.prodMk measurable_id) f

theorem test_eq {I' Z' : Type} {f : ℝ → Table.Map W}
    {g : ℝ → Table.Map (Surface.State I' Z' M n)}
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (s : Activation.Label I Z) (s' : Activation.Label I' Z')
    (he : ∀ᶠ t in 𝓝 0, ∀ x : V, f t (s,x) = g t (s',x)) (j : ℕ) :
    test s (coeff 0 f j) = test s' (coeff 0 g j) := by
  refine Table.ext fun x => ?_
  have h₁ := (expands hf).map (Table.eval (s,x))
  have h₂ := (expands hg).map (Table.eval (s',x))
  have hh := congrFun (h₁.unique h₂ (he.mono fun t ht => by
    simp only [Function.comp_apply,Table.eval_apply,zero_add,ht])) j
  simpa only [test,N.pre_apply,Function.comp_apply,Table.eval_apply] using hh

def entry (R : Rows M n) (T : ℕ → Table.Map V) (j : ℕ) (x : V) (p : Y) :=
  ∑ i ∈ range (j+1), N.eval _ (R p i x) (T (j-i))

theorem kernel_entry {T : Reading Y Unit M n} (ht : η.val ≤ θ.val)
    (hT : Scaled η θ T) (j : ℕ) (w : U) (p : Y)
    {t : ℕ → Table.Map V} (he : ∀ s k, test s (T θ k) = t k) :
    ∑ i ∈ range (j+1), N.eval _ (Surface.charge η w • kernel θ R p η i w) (T η (j-i)) =
      entry R t j w.2 p := by
  refine sum_congr rfl fun i _ => ?_
  rw [tested_at θ R p η ht hT]
  exact congrArg (N.eval _ _) (he _ _)

theorem total_entry (s : Label I Z) (T : ℕ → Table.Map W) (j : ℕ) (g : V)
    {t : ℕ → Table.Map V} (he : ∀ k, test s (T k) = t k) :
    ∑ i ∈ range (j+1), N.eval _ (tag s (∑ p, R p i g)) (T (j-i)) =
      ∑ p, entry R t j g p := by
  rw [show (fun p => entry R t j g p) =
    (fun p => ∑ i ∈ range (j+1), N.eval _ (R p i g) (t (j-i))) from rfl,sum_comm]
  refine sum_congr rfl fun i _ => ?_
  rw [tag,N.eval_reindex,map_sum,_root_.sum_apply]
  exact sum_congr rfl fun p _ => congrArg (N.eval _ _) (he _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Start.Global.Chart
end
