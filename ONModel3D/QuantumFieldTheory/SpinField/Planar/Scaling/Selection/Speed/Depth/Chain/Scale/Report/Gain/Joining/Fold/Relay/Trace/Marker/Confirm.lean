module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Anchor.Aligned
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Trace.Marker.Active
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Keep
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-! Match the direct sample to the restored real child. The selected reading retains its actual zero coefficient and all measured positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker

open Critical Filter Finset Real Reference TreeJet WordJet PowerSeries
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Restore.Terminal (point_mem)
open Wedge (tolerance)
open Exchange.Cost (Rate)
open Relay.Layout (Placed domain Readout)
open Relay.Positive (divisor inner Distance)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {ν : State} {m N j L k s B n₀ : ℕ}
    {K : Channel (width m) A} {t : Rate k} {ρ : Spacing}
    {α C ε γ η M Z H χ D A₀ : ℝ} {β : Group3 →* Equiv.Perm A}
    {Q : Model (↥(domain m j) → A)} {hc : Meet.Mixing.Interior K}
    {U : ℤ → Expansion ℕ A X} {x : X} {q : Letters A}
    {lab : Fin 2 → A → ℝ}

local notation "a₀" => TreeJet.Layout.diameter (inner ρ)
local notation "a₁" => TreeJet.Layout.diameter ρ
local notation "l" => (-(j:ℤ))

open Network
open Network.Flow.Mark (Book)
open QFTInfra.Foundation (Point radius)
open Restore (positions)

variable {κ : Type} [Fintype κ]
    {n i : ℕ} {R r : Spacing} {δ : ℝ} {p : Site}
    {F : Flow.Frame κ} {b : Book κ}
    {g₁ : Readout A ℝ m N j ρ}
    (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n)

local notation "v" => Layout.level F.ratio r i
local notation "f₁" => Positive.child K Q lab U x s t N ρ
local notation "F₁" => Positive.select k (Arm.test ε k j) χ g₁ f₁

set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

theorem confirm (he : ∀ T, Profile.base ∘ Profile.test U s l (S := T) = Meet.Mixing.mean q T)
    (hr : Positive.Ready m j n₀ b.unit ρ v)
    (hi₀ : Layout.Zone m N j p R (inner ρ) b.unit v)
    (hz : Positive.Budget t j D A₀ ε χ)
    (ha : Active h.interior t N n₀ ρ Q lab U s x D A₀)
    (hg : Anchor.Aligned h hi Q lab q g₁) (hD : ∀ a o, |g₁ a o| ≤ D)
    (hD₁ : 1 ≤ D) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1/2) :
    ∃ f, Terminal h hi Q lab U s x k ε χ D (t.cap+2) A₀ g₁ f := by
  refine ⟨F₁,Positive.select_leg p b.unit v k _ hD₁ hχ hχ' hD f₁,
    Positive.select_fixed p b.unit v k _ _ g₁ f₁,?_⟩
  intro y hy hm c h₀ e a
  let T := e.sample h.interior
  let V := Expense.pointKernel A ⟨a.1,point_mem e⟩
  let u := Exchange.Lift.read lab (divisor lab U s l x a.2.1) c
  have h₁ : g₁ a = Q.average T V (fun i => coeff 0 (u i)) :=
    (hg hy hm c).trans (congrArg (Q.average T V) (Positive.read_zero lab x he a.2.1 c).symm)
  have h₂ : ∀ o, |Q.average T V (fun i => coeff 0 (u i)) o| ≤ D := h₁ ▸ hD a
  obtain ⟨hl,hb,hz'⟩ := ha a hr.fine hr.child (hi₀.foot hy) e h₂
  have h₃ : ∀ o, coeff 0 ((f₁) a o) = g₁ a o :=
    fun o => (hz' o).trans (congrFun h₁ o).symm
  rw [hz.keep h₃ hb]
  exact hl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Trace.Marker
end
