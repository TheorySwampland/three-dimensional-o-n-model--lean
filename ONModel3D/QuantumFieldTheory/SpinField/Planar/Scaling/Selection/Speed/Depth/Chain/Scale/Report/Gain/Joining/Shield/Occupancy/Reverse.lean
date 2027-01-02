module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Occupancy.Grade
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Direct.Initial.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Seed.Assigned

/-! Every coefficient of the physical inverse stays in the visited region. Summing the microscopic assignments preserves this support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy

open Finset Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Precision.Seed (Bare Mark valid)
open Acceleration.Support (Carrier Fiber)
open Acceleration.Start.Local (site region)
open Acceleration.Start.Transfer
open Translation.Reversal.Monomial (unassigned)
open scoped Classical NNReal

variable {κ Z : Type} {F : Frame κ} {T : Tuning κ}
    {V Y X : Finset Site} {S R : Finset ↥V} {i : ↥V}
    {B C K u r b t : ℝ} {η θ a : Wide} {s : ℝ≥0}
    {D : Bare F u r X η θ B} {D' : Bare F u r X η θ C}

set_option maxHeartbeats 900000

open Shield.Zoom (Columns)
open Activation.Record (singleRow row)
variable [Fintype Z] {A : Type} (c : Columns A F u r θ)
    (z : Z) {P : Kernels ↥V Z F u r X η θ B C K}
    (h : Keeps P) (ha : η.val < a.val) (hb : a.val < θ.val)
    {U W : Finset Site}

local notation "D₀" => Record.tighten (record P) ha hb

include h in
theorem assigned (hy : Y ⊆ X) (hd : Disjoint Y V) (x : ↥Y → A)
    (W : Finset Site) (n : ℕ)
    (f : Table.Map (State ↥V Z F u r X))
    (hf : ∀ w, tracked w = W → Sound w → f w = 0) :
    N.eval _ ((D₀).activation (singleRow c ↥V z X Y x) tracked measurable_tracked W n) f = 0 := by
  have hp := (D₀).reverse_grade (singleRow c ↥V z X Y x)
    (((guarded P h n).tighten ha hb).operation_local n) (source c z x hy hd n)
  rw [Record.activation,Record.part,N.eval_push]
  refine hp _ fun w hw => ?_
  change penalty n w ≤ 0+n at hw
  have hs : Sound w := by
    by_contra hn
    rw [penalty,ite_eq_right hn] at hw
    omega
  rw [N.pull_apply,id_eq]
  split
  · rename_i he
    rw [hf _ he hs,mul_zero]
  rw [zero_mul]

variable [Fintype A] [MeasurableSpace A] [Nonempty A]
    (T₀ : Translation.Tilt A)
    {Q : Kernels ↥V Z F u r T₀.zone η θ B C K}
    (hQ : Keeps Q)
    (d : Record.Crops (record Q) tracked (Label.start z,∅,Acceleration.Support.unit F u r T₀.zone))

include hQ d in
theorem coefficient (hu : U ⊆ T₀.zone) (hw : W ⊆ T₀.zone)
    (hd : Disjoint U V) (t : ℝ) (n : ℕ)
    (f : Table.Map (State ↥V Z F u r T₀.zone))
    (hf : ∀ w, tracked w = W → Sound w → f w = 0) :
    N.eval _ (row T₀ c z Q ha hb U t W n) f = 0 := by
  rw [row,Record.assigned_activation T₀ c ↥V z Q ha hb d hu hw,map_sum,_root_.sum_apply]
  refine sum_eq_zero fun Y hY => ?_
  have hy : Y ⊆ U := (mem_powerset.mp hY).trans inter_subset_left
  rw [map_sum,_root_.sum_apply]
  refine sum_eq_zero fun x _ => ?_
  rw [map_smul,_root_.smul_apply,assigned c z hQ ha hb (hy.trans hu)
    (Disjoint.mono_left hy hd) x W n f hf,smul_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Route.Trace.Occupancy
end
