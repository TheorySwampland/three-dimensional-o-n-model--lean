module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Relay.Positive.Endpoint

/-! Put both readings into the original book while keeping its
scalar assignments and the prescribed absorption allowance. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive

open Critical Finset Real Reference WordJet PowerSeries Network
open TreeJet (Baseline Consistent table Model StableLaw Transferable)
open Exchange.Cost (Rate)
open Exchange.Lift (read at_site)
open QFTInfra.Foundation (Point radius)
open Restore (positions)
open Restore.Terminal (parent point_mem parent_mem reserve parent_dist)
open Layout (Readout)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Network.Flow.Mark (Book)
open scoped Classical

variable {A X κ : Type} [Fintype A] [Fintype κ] [MeasurableSpace A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m N j B n i n₀ s k P : ℕ} {p : Site} {R ρ r : Spacing}
    {δ χ D A₀ ε : ℝ} {t : Rate k} {K : Channel (width m) A}
    {F : Flow.Frame κ} {b : Book κ} {lab : Fin 2 → A → ℝ}
    {U : ℤ → Expansion ℕ A X} {x : X} {q₀ q₁ : Letters A}
    {g₁ g₀ : Readout A ℝ m N j ρ}
    (h : Layout.Context K N j B n p R ρ F b δ r) (hi : i ≤ n) (hp : ‖p‖ ≤ width m)
    (hb : Baseline U s (-(j:ℤ)))

local notation "v" => Layout.level F.ratio r i
local notation "Q" => table hb (Layout.domain m j) x
local notation "l" => (-(j:ℤ))
local notation "d" => Wedge.tolerance k
local notation "H" => TreeJet.Layout.budget m N
local notation "N₀" => Layout.height b.unit (parent m v)
local notation "f₁" => child K Q lab U x s t N ρ
local notation "f₀" => raised K Q lab U x s t N ρ p N₀
local notation "F₁" => select k (Arm.test ε k j) χ g₁ f₁
local notation "F₀" => select k (Arm.test ε k j) χ g₀ f₀
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem confirm (hu : Consistent U s l)
    (he : ∀ T, Profile.base ∘ Profile.test U s l (S := T) = Meet.Mixing.mean q₁ T)
    (he' : ∀ T, Profile.base ∘ Profile.test U s (l+1) (S := T) = Meet.Mixing.mean q₀ T)
    (hr : Ready m j n₀ b.unit ρ v) (hz : Budget t j D A₀ ε χ) (hm : Moment t j P)
    (ht : Transferable K H j k (t.s j) d (t.τ j) Q)
    (hs : StableLaw K H j k (t.s j) d (t.τ j) Q)
    (hh : Samples hr hp h.interior hb x lab hz.late.bounds)
    (hg : Restore.Terminal.Exact h hi hp Q lab q₁ q₀ g₁ g₀)
    (hD : ∀ a o, |g₁ a o| ≤ D) (hD' : ∀ a o, |g₀ a o| ≤ D)
    (hD₁ : 1 ≤ D) (hχ : 0 ≤ χ) (hχ' : χ ≤ 1/2) :
    ∃ a b₀ : Readout A Direction m N j ρ,
      Terminal h hi hp Q lab U s x k P ε χ D (t.cap+2) A₀ (t.decay/2) g₁ g₀ a b₀ := by
  refine ⟨F₁,F₀,select_leg p b.unit v k _ hD₁ hχ hχ' hD f₁,
    select_leg p b.unit v k _ hD₁ hχ hχ' hD' f₀,
    select_fixed p b.unit v k _ _ g₁ f₁,select_fixed p b.unit v k _ _ g₀ f₀,?_,?_,?_⟩
  · exact fun hy hpos c => (endpoint h hi hp hb hu he he' hr hz hm ht hs hh hg hD hD' hy hpos c).1
  · exact fun hy hpos c => (endpoint h hi hp hb hu he he' hr hz hm ht hs hh hg hD hD' hy hpos c).2.1
  intro hscale y hy hpos c
  exact
    (endpoint h hi hp hb hu he he' hr hz hm ht hs hh hg hD hD' hy hpos c).2.2 hscale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Relay.Positive
