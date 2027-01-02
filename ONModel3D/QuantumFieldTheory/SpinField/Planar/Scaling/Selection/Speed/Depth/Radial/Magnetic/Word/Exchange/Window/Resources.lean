module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Cost.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Translation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Lift.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Supply
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Whole

/-! Collect the common test cylinders, the two simultaneous stability estimates, the directional transfer, and the physical stages on a single late interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Survey (extentBox Index)
open Wedge (tolerance)
open Recovery.Letter.Restart.Symmetry (Group3)
open Chain.Scale.Report.Gain.Carrier.Tier (Respects)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {U : ℤ → Expansion ℕ A X}
    {m k s j L : ℕ} {n : ℤ} {l : Filter ℕ} {N : ℕ → ℕ} {x : X}
    {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {t : Cost.Rate k} {ν : State} {Z a σ : ℝ}
    {hc : Meet.Mixing.Interior K} {p : Expense.Price ν m t.high}
local notation "B" => Layout.budget m 1
local notation "S" => box (extentBox m j)
local notation "D" => exp (B*(j:ℝ))

structure Resources (K : Channel (width m) A) (t : Cost.Rate k) (j : ℕ)
    (h : Baseline U s n) (x : X) : Prop where
  stable : StableLaw K B j k (t.r j) (tolerance k) (t.τ j) (table h (box (extentBox m j)) x)
  light : StableLaw K B j k (t.s j) (tolerance k) (t.τ j) (table h (box (extentBox m j)) x)
  transfer : Transferable K B j k (t.s j) (tolerance k) (t.τ j) (table h (box (extentBox m j)) x)
  advance : Survey.Advances K (U n) (U (n+1)) s x k (Probe.size B j) (t.τ j)
  shift : Lift.Move U s n x (box (extentBox m j)) k (exp (B*(j:ℝ))) (t.τ j)

theorem resources (hp : Production l N K U) (hc : Meet.Mixing.Interior K)
    (hr : Respects β K) (hi : Expense.Internal l N β U)
    (hf : Exchange.Forward l N K U) (hs : Shifted l N U)
    (p : Expense.Price ν m t.high) :
    ∃ d, ∀ᶠ s in l, ∀ j ∈ Icc d (N s),
      Expense.Available p hc β U k t.power s j ∧
        ∀ h : Baseline U s (-(j:ℤ)), ∀ x : X, ‖x‖ ≤ 1 → Resources K t j h x := by
  refine later_iff.mp ?_
  have hd := Wedge.tolerance_pos k
  filter_upwards [hp.stable B k t.positive hd (t.power+10),
    hp.stable B k t.low_pos hd (t.power+10),
    hp.transferable B k t.low_pos hd (Cost.half k) (t.power+10),
    hf k B (t.power+10), hs k B (t.power+10),
    Expense.stages p hp hc hr hi k t.power,late_high.eventually (eventually_ge_atTop 1)]
    with z h₁ h₂ h₃ h₄ h₅ h₆ hj
  refine ⟨h₆,fun h x hx => ?_⟩
  have hb := Layout.window_le m 1 hj
  exact ⟨h₁ h x hx _ hb,h₂ h x hx _ hb,h₃ h x hx _,h₄ x hx,h₅ x hx _ hb⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Window
end
