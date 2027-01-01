module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange.Sign
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Expense.Denominator

/-! Apply the physical lower bound on the pair mass and convert the sum of the two marginal errors to the requested power. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange

open Critical Filter Finset WordJet PowerSeries Reference Real
open Profile (Panel base)
open Meet (PositiveScale window depth)
open Meet.Mixing (mean)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Letter
open Survey (shell thickness)
open scoped Classical Topology

variable {A X : Type} [Fintype A] [MeasurableSpace A] [Nonempty A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {m g s j k r D : ℕ} {K : Channel (width m) (A × Tag.Bits)}
    {U : ℤ → Reference.Expansion ℕ (A × Tag.Bits) X}
    {l : Filter ℕ} {a : ℕ → ℝ} {y : ℕ → X}
    {p q : ℕ → ℤ → Letters (A × Tag.Bits)}
    {w : List Signal.Mark} {ζ γ z₀ z₁ : ℝ}
local notation "B₀" => TreeJet.Layout.budget m 1
local notation "Y" => shell m g (thickness 4 j)
local notation "V" => Survey.sites K Y w
local notation "P" => p s (-(j:ℤ))
local notation "Q" => q s (-(j:ℤ))
local notation "mark" => fun c (x : A × Tag.Bits) => ζ * Tag.mark c x
local notation "T" => measured K Y mark w s j P (y s) z₀ z₁

theorem raw (h : (T).Valid U) (hγ : 0 ≤ γ) (ha : 0 < a s) (hs : 2*a s ≤ 1)
    (hr : Expense.Record K g j w)
    (hu : base ∘ Profile.test (S := V) U s (-(j:ℤ)) = mean Q V)
    (hb : ∀ i : Survey.Index w, |ζ| ≤ exp (γ*j) *
      √(Survey.referenceMass (K := K) (g := g) (H := thickness 4 j) mark w Q i))
    (hv : Tests K U k s j P (y s) (a s^(r+1))) :
    ((T).table U h).Raw k (exp (γ*j)^2) (a s^r) := by
  have ht := sign h hγ (pow_pos ha _).le hr (fun i => by
    rw [show base (Profile.test U s (-(j:ℤ)) (Survey.reference K Y mark w i)) =
      mean Q V (Survey.reference K Y mark w i) from congrFun hu _]
    exact hb i) hv
  have he : 2 * a s^(r+1) ≤ a s^r := by
    rw [pow_succ',← mul_assoc]
    exact mul_le_of_le_one_left (pow_pos ha _).le hs
  refine ⟨ht.1.trans he,fun i hi => ?_⟩
  obtain ⟨v,hv₀,hv₁⟩ := ht.2 i hi
  exact ⟨v,hv₀,hv₁.trans he⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exchange
end
