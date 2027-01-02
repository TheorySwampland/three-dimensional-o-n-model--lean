module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Constant
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Estimate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Restore.Terminal.Shell
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Test the restored zero-order table and the two physical predictions on the same register. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare

open Critical Filter Finset MeasureTheory NonGaussian Reference WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width center)
open Recovery.Letter (Sensor)
open Network
open Network.Flow.Mark (Book)
open Relay.Layout (Readout wall mark batch)
open TreeJet (Model Menu Measured StableLaw Located fare_reference)
open scoped Classical Topology

attribute [local instance] Panel.finite

set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {A κ : Type} [Fintype A] [Fintype κ]
    {m N j B n i L D : ℕ} {p : Site} {R ρ τ r : Spacing} {K : Channel (width m) A}
    {ε H M M' δ c : ℝ} {F : Flow.Frame κ} {d : Fee κ} {b : Book κ}
    {P : Sensor A 0 L} {Q : Model (↥(Layout.domain m j) → A)}
    {f f' : Readout A Direction m N j ρ} {g g' : Readout A ℝ m N j ρ}
    {h : Layout.Context K N j B n p R ρ F d.book ε r} {hi : i ≤ n}

local notation "v" => Layout.level F.ratio r i
local notation "Y" => h.plan.panel h.interior P
local notation "W" => wall L B R r i
local notation "z₀" => center 0 L p
local notation "χ" => Layout.precision d.u

omit [Fintype A] in
theorem of_fixed {σ : ℝ} (ht : d.r = Arm.test σ d.k j)
    (hr : Layout.Leg p d.book.unit r f g d.D χ d.k (Arm.test σ d.k j))
    (hz : Layout.Fixed p d.book.unit r f g) :
    Reading d p r f g (6*d.D) := by
  have hd := d.u.height
  refine ⟨by linarith only [hd],fun x _ hx c o => ⟨?_,hz x hx c o⟩⟩
  rw [ht]
  exact hr.price x hx c o

def realCost (d : Fee κ) (c G D η : ℝ) :=
  TreeJet.Replace.loss d.u.l d.u.H (c*c) (max 1 (c*max G D))*η

theorem cost_pos {G Z η : ℝ} (d : Fee κ) (c : ℝ) (hη : 0 ≤ η) :
    0 ≤ realCost d c G Z η := by
  have hh := d.u.tuning.weight
  have hm := le_max_left 1 (c*max G Z)
  exact mul_nonneg (mul_nonneg
    (mul_nonneg (mul_nonneg (zero_le_one.trans hh) (Nat.cast_nonneg _)) (mul_self_nonneg c))
    (pow_nonneg (zero_le_one.trans hm) _)) hη

variable {G Z η η₀ : ℝ}
    {hν : IsFreeBoundaryState betaChi d.ν}

theorem restored (hd : Restore.Resolved hν h hi P g Z η₀)
    (hr : Restore.Terminal.Close h hi P Q g' g G η)
    (hL : (B:ℝ)^n ≤ R.val*width L)
    (hη : 0 ≤ η) (ht : Relative.CutPrice c) (hc : 0 < c)
    (f' : Readout A Direction m N j ρ) :
    Close h hi P (lift g) f' g g' (realCost d c G Z η) :=
  hr.shell hd hL d.u.budget hη ht hc (lift g) f'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
