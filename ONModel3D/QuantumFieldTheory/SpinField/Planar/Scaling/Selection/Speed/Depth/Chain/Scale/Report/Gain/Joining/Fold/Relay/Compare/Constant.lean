module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Compare.Reading
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

/-! Use the same restored scalar table as a constant signed template on all internal layers. -/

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

def lift (g : Readout A ℝ m N j ρ) : Readout A Direction m N j ρ :=
  fun a o => C (g a o)

omit [Fintype A] in
theorem constant (hg : ∀ x, QFTInfra.Foundation.radius x ≤ 4 → ∀ c o,
    |g (mark p d.book.unit r x c) o| ≤ d.D) :
    Layout.Leg p d.book.unit r (lift g) g d.D χ d.k d.r ∧
    Reading d p r (lift g) g d.D := by
  have hh (x) (hx : QFTInfra.Foundation.radius x ≤ 4) (c o) :
      testNorm d.k d.r (lift g (mark p d.book.unit r x c) o) ≤ d.D := by
    rw [lift,testNorm,radius_C,realNorm_eq]
    exact hg x hx c o
  have hd := d.u.height
  have he := Layout.precision_pos d.u
  refine ⟨⟨fun x hx c o => (hh x hx c o).trans (by linarith only [hd]),hg,?_⟩,
    hd,fun x _ hx c o => ⟨hh x hx c o,?_⟩⟩
  · intro x hx c o
    rw [lift,sub_self,map_zero]
    positivity
  rw [lift,coeff_zero_eq_constantCoeff_apply,constantCoeff_C]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Compare
end
