module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Restored
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Price the actual terminal difference against the exact internal scalar system at every stopping index. -/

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

def charge (d : Fee κ) :=
  signed d d.D + signed d (6*d.D)

def cap (d : Fee κ) :=
  expense d d.D + expense d (6*d.D)

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A] [DecidableEq κ]
    {G Z η η₀ σ : ℝ} {hν : IsFreeBoundaryState betaChi d.ν}
    {a : ℕ → Readout A ℝ m N j ρ}

local notation "S₀" => h.system Q (fun i => lift (a i)) a

theorem invoice (hm : Measured P d.ν Q) (hD : TreeJet.Layout.budget m N ≤ D)
    (hs : StableLaw K D j d.k d.r χ d.η Q)
    (hd : Restore.Resolved hν h hi P (a i) Z η₀) (hz : Z ≤ d.D)
    (hr : Restore.Terminal.Close h hi P Q g (a i) G η)
    (hL : (B:ℝ)^n ≤ R.val*width L)
    (hη : 0 ≤ η) (ht : Relative.CutPrice c) (hc : 0 < c)
    (he : d.r = Arm.test σ d.k j)
    (hl : Layout.Leg p d.book.unit v f g d.D χ d.k (Arm.test σ d.k j))
    (hf : Layout.Fixed p d.book.unit v f g) (z : κ) :
    Rated S₀ d (Y i) ((S₀).outside i z-(h.outside hi f g z).value) d.k (charge d) (cap d) ∧
    Rated S₀ d (Y i) ((S₀).outside i z-(h.outside hi f g z).value) 0
      (realCost d c G Z η*d.u.M₀) (cap d) := by
  have hu := (constant (d := d) (p := p) (r := v) (g := a i)
    fun x _ a₀ o => (hd.cap (mark p d.book.unit v x a₀) o).trans hz).2
  exact estimate hν hm hD hs h hi hu (of_fixed he hl hf) (cost_pos d c hη)
    (restored hd hr hL hη ht hc f) z

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
