module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Survey
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Confirm

/-! The ordinary calibration and the actual scalar table supply both
signed endpoints on the whole arm. No choice of the cost parameters
is made at an individual position or at a direction. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Finset Real Reference WordJet Network
open TreeJet (Baseline Consistent table)
open Exchange.Cost (Rate)
open QFTInfra.Foundation (Point radius)
open Layout (Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth)
open Recovery.Letter.Restart.Symmetry (Group3)
open scoped Classical

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i n₀ s k P L : ℕ} {p : Site} {R ρ r : Spacing}
    {δ χ D A₀ ε α C H M Z e : ℝ} {t : Rate k} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {lab : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X} {x : X} {q₀ q₁ : Letters A}
    {β : Group3 →* Equiv.Perm A} {ν : State} {w : Expense.Price ν m t.high}
    {g₁ g₀ : Readout A ℝ m N j ρ}
    (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (hb : Baseline U s (-(j:ℤ)))

local notation "v" => Layout.level F.ratio r i
local notation "Q" => table hb (Layout.domain m j) x
local notation "l" => (-(j:ℤ))

set_option maxHeartbeats 2200000 in
set_option maxRecDepth 4096 in
theorem deliver (hq : Baseline U s (l+1)) (hu : Consistent U s l) (hu' : Consistent U s (l+1))
    (he : ∀ T, Profile.base ∘ Profile.test U s l (S := T) = Meet.Mixing.mean q₁ T)
    (he' : ∀ T, Profile.base ∘ Profile.test U s (l+1) (S := T) = Meet.Mixing.mean q₀ T)
    (ha : Growth ν α C) (hM : 0 ≤ M) (hH : 0 < H) (hrel : Exchange.Cost.Relative ν H)
    (hm : Expense.Marked β lab) (hZ : 1 ≤ Z) (hz : ∀ a z, |lab a z| ≤ Z)
    (hcap : Expense.exponent C M (2*Z) m ≤ t.cap)
    (ht : Terms t j P Z (Exchange.Cost.ratio C H M (inner ρ)) e D A₀ ε χ)
    (hproj : Exchange.Window.Project h.interior β t w Z e j) (hl : w.Late j Z)
    (hw : Row h.interior β t w lab hb x q₁ q₀ N L n₀ M)
    (hr : Ready m j n₀ b.unit ρ v)
    (hg : Scale m j v → exp (log (width m)/2*j) ≤ Layout.diameter (inner ρ) b.unit v)
    (h₀ : Restore.Terminal.Exact h hi hp Q lab q₁ q₀ g₁ g₀)
    (hD : ∀ a o, |g₁ a o| ≤ D) (hD' : ∀ a o, |g₀ a o| ≤ D)
    (hD₁ : 1 ≤ D) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1/2) :
    ∃ a b₀ : Readout A Direction m N j ρ,
      Terminal h hi hp Q lab U s x k P ε χ D (t.cap+2) A₀ (t.decay/2) g₁ g₀ a b₀ := by
  have hs : Samples hr hp h.interior hb x lab ht.budget.late.bounds :=
    survey hr hp h.interior hb hq hu hu' he he' ha hM hH hrel hm hZ hz hcap
      ht hproj hl hw.stage hw.small hw.signed (hw.parent _ hr.raised hr.parent)
      (hw.child _ hr.fine hr.child) hg
  exact confirm h hi hp hb hu he he' hr ht.budget ht.moment hw.transfer hw.stable hs h₀
    hD hD' hD₁ hχ hχ'

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
