module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Row
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Restore.Site.Price.Terminal
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Complete

/-! The field comparison, coefficient estimates and raw approximation use the same rows and one geometric exponent on the whole retained family. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter Finset WordJet PowerSeries Reference Real
open Network.Flow.Mark (Book)
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open Meet.Weight (Room)
open Contact (Realization Words Label Request marks Endpoints)
open Magnetic.Word.Geometry (Ready)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Recovery.Letter.Restart.Symmetry (Group3)
open Equator.Window.Ramp.Budget.Plan.Scale (Growth State)
open Survey (shell thickness)
open scoped Classical Topology

variable {A X κ : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] [Fintype κ] [DecidableEq κ] [NormedAddCommGroup X] [NormedSpace ℝ X]
    {b : Book κ} {F : Network.Flow.Frame κ} {m g D B₀ : ℕ}
    {K : Channel (width m) (A × Tag.Bits)}
    {p q : ℕ → ℤ → Letters (A × Tag.Bits)} {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {l : Filter ℕ} {a P : ℕ → ℝ} {N : ℕ → ℕ} {y : ℕ → X}
    {R : ℕ → F.Tone → ℝ} {Z : ℕ → Network.Table.Map F.Tone}
    {β ε ζ C C₁ C₂ C₃ C₄ B L c B' L' c' γ M η H : ℝ}
    {ν : State} {ρ : Group3 →* Equiv.Perm (A × Tag.Bits)}
    {f : Values F a B₀}

local notation "Y" => fun j => shell m g (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "τ" => Request F ε a B₀ D
local notation "Λ" => comap (Request.time (F := F) (ε := ε) (a := a) (B := B₀) (D := D)) l
local notation "W" => row K Y mark p b y f

set_option maxHeartbeats 1400000 in
theorem priced_complete (ha : PositiveScale l a) (hy : ∀ᶠ s in l, ‖y s‖ ≤ a s)
    (hu : ∀ s i S, base ∘ Profile.test (S := S) U s i = mean (q s i) S)
    (ht : Trace.Trial l a K p U y) (hγ : 0 ≤ γ)
    (ho : Observed K g ζ q l F b P N ε C γ) (hi : Inside l F a P N C B₀ D)
    (he : Contact.Expenses K Y mark q U l F b P N ε C₂) (hi₂ : Inside l F a P N C₂ B₀ D)
    (hD : 1 ≤ D) (hB : 1 ≤ B) (hL : 0 ≤ L)
    (hl : ∀ᶠ v : τ in Λ, (v.word.card:ℝ) ≤ H * window a v.time)
    (hv : PricedActive K Y mark q p b ε B L c l Z β D f) :
    let u := slots K Y mark p b y U D B f
    Meet.Graph.Growth Λ (a ∘ Request.time) (Request.value u) ∧
    Meet.Graph.Transfer Λ (a ∘ Request.time) (Request.value u) (H*log (2*B*(1+L))) c D := by
  have hr := hv.rows (y := y) hu hB hL
  refine priced_terminal (w := W) (g := fun v : τ => exp (γ*depth a D v.time)^2)
    (γ := 1+2*γ) (D := D) (L := H) (c := c)
    (H := B*B₀) (scale ha) hB hL (mul_nonneg (zero_le_one.trans hB) (Nat.cast_nonneg _))
    (hr.mono fun _ h => h.1) ?_ (.of_forall fun v => row_mass v)
    (hr.mono fun _ h => h.2.2) (hr.mono fun _ h => h.2.1)
    (coefficients ha hy hu he hi₂ hD) (by positivity) ?_
    (approximation ha hu ht hγ ho hi hD)
  · filter_upwards [hl] with v h
    unfold row
    rw [count]
    exact h
  filter_upwards [visit.eventually ((Observation.top ha hD).eventually_ge_atTop 1)] with v h
  exact growth hγ h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
