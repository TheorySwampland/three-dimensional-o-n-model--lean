module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Observed

/-! At each retained depth the same high order controls every terminal observation on the request filter. -/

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

omit [DecidableEq κ] [Fintype κ] [MeasurableSingletonClass A] in
set_option maxHeartbeats 900000 in
theorem approximation (ha : PositiveScale l a)
    (hu : ∀ s i S, base ∘ Profile.test (S := S) U s i = mean (q s i) S)
    (ht : Trace.Trial l a K p U y) (hγ : 0 ≤ γ)
    (ho : Observed K g ζ q l F b P N ε C γ) (hi : Inside l F a P N C B₀ D)
    (hD : 1 ≤ D) (r : ℕ) :
    ∀ᶠ k in atTop, ∀ᶠ v : τ in Λ, ∀ h : (W v).Valid U,
      ((W v).table U h).Raw k (exp (γ*depth a D v.time)^2) (a v.time^r) := by
  have h₀ : ∀ᶠ s in l, 2*a s ≤ 1 := by
    filter_upwards [ha.zero.eventually_le_const (by norm_num : (0:ℝ)<1/2)] with s hs
    linarith only [hs]
  filter_upwards [tests ht hD (r+1)] with k hk
  filter_upwards [hi.at_word (ε := ε) ho,visit.eventually ha.pos,
    visit.eventually h₀,visit.eventually hk] with v hv hp h₀ hk h
  exact raw h hγ hp h₀ hv.1 (hu _ _ _) hv.2 hk

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
