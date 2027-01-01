module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Delivery.Estimate
import Mathlib.Tactic.Linarith

/-! The reserved rate pays for the cut tree on the very panel used to read ordinary words. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology

open Critical MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Meet.Restart
open UniqueCFT.Report (Law)
open Network.Eliminate (low)
open Survey (panel shell thickness)
open Meet.Mixing (mean)
open Meet.Weight (actual)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)
    {κ : Type} [Fintype κ] [DecidableEq κ]
    {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {a G B n₀ k₀ n₁ b₀ : ℕ} {ζ η η₀ α τ₁ D₁ q₁ M₁ M₂ d₁ : ℝ} {R₀ ρ : Spacing}
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {Z : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {Q₁ : FieldLaw 2} [FiniteDimensional ℝ (low Q₁ b.base d₁)]
    {E : OrthonormalBasis κ ℝ (low Q₁ b.base d₁)}
    {rate : Arm.Rate} (v : Setting ν b D₁ M₁ M₂ q₁ rate)
    {C₁ C₂ L₁ b₁ b₂ : ℝ} {M : ℕ → F.Tone → ℝ}
local notation "P" => Chain.accepted ν g m z t L
local notation "K" => Lookup.channel ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x
local notation "V₀" => fun n i => U (Depth.move i (n+a))
local notation "U₀" => actual w N
local notation "J₀" => Meet.Weight.threshold w N
local notation "p₀" => Profile.sample (fun i => panel K ((Y) i) mark) Z

include v in
set_option maxHeartbeats 3200000 in
set_option maxRecDepth 5000 in
theorem trees (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ) (hset : Target.Setup hν η) (hη : ε ≤ η)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ)
    (hρ : 64*ρ.val ≤ α) (hh : HeightBound hν ρ D₁)
    (hq : (B:ℝ)^(-τ₁) = q₁)
    (hb : ∀ s n, Baseline Z s n) (hs : ∀ s n, Consistent Z s n)
    (he : ∀ s n S, Profile.base ∘ Profile.test Z s n (S := S) = mean (V₀ s n) S)
    (hprod : Production l U₀ K Z)
    (hex : Contact.Expenses K Y mark V₀ Z l F b J₀ U₀ α C₁)
    (hend : Contact.Endpoints K Y mark V₀ l F b J₀ U₀ M α C₂ b₁ L₁ b₂)
    (h₁ : 1 ≤ b₁) (hL : 0 ≤ L₁)
    (hr : ∀ b₀ ≥ 1, Adjust.Geometry F b m G b₀ B R₀ ρ α)
    (hap : ε ≤ (Thick.aperture hν).choose)
    (hring : ε ≤ (Transfer.ring hν).choose)
    (haxis : ∀ n₁ : ℕ, ∀ᶠ n in l, ∀ y : F.Tone, F.size y ≤ J₀ n →
      Axis.Core hν b E R₀ B (time₀ (n+a)) y M₁ M₂ τ₁ n₁) :
    Contact.Trees l F b J₀ U₀ p₀ rate := by
  obtain ⟨k₀,n₀,hk₀,h₀⟩ := (Thick.aperture hν).choose_spec.2
  obtain ⟨k₁,n₁,_,h₁'⟩ := Entry.shared hν hring
  let b₀ := max k₀ k₁
  have hr' := hr b₀ (Nat.succ_le_of_lt hk₀ |>.trans (le_max_left ..))
  have hm : 1 < width m := by exact_mod_cast F.period_gt.trans_eq hr'.width_eq
  obtain ⟨C₀,D₀,c₀,c,hc⟩ := Adjust.cap hν (Lookup.interior ψ f g m z D) hm hr'.index hf
  exact (estimates L v u hf hset hη hw hN hl hP hζ hρ hh hq hb hs he hprod hex hend h₁ hL
    hc hr' hap h₀ (le_max_left ..) (h₁' b₀ (le_max_right ..)) (haxis n₁)).trees v.reserve.rate

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet
end
