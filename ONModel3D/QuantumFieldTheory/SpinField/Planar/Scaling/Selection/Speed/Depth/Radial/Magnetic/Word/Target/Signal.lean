module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Reserve
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Unit

/-! The chosen tolerance applies to every actual masked reader even if a restart occurs before the survey. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target

open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (Tree domain)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent iterate)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (drawn)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {A J : Type} [Fintype A] [Fintype J] [MeasurableSpace A] [MeasurableSingletonClass A]
    {q r m : ℕ} {ψ : RealTest} {f : Piece.Row q r → RealTest}
    {R : Tag.Vector (Piece.Row q r) → Law A} {e : Tag.Gain}
    {ε d δ τ freq z t : ℝ} {g : J → RealTest}
    {hν : IsFreeBoundaryState betaChi ν} {hS : IsRawField S}
    {h : Tag.Fits ν ε f R e d} {hψ : Stair.Interior ψ}
    {D : (Tag.Slot (Piece.Row q r) J → ℝ) → Law (A × Tag.Bits)}
    {l : Filter ℕ} {w N : ℕ → ℝ} (L : ℕ)

local notation "P" => Chain.accepted ν g m z t L
local notation "Q" => Lookup.masked hν hS h hψ P freq g m z D L
local notation "K" => Lookup.channel ψ f g m z D
local notation "H" => Lookup.interior ψ f g m z D
local notation "U" => Lookup.letters hν S h ψ freq g m z t D L
local notation "Tip" => Meet.Terminal.rule («K» := K) H


open Meet.Weight (threshold actual start)
variable {κ : Type} {F : Network.Flow.Frame κ} {b : Network.Flow.Mark.Book κ}
    {a G B : ℕ} {ζ η α : ℝ} {R₀ : Spacing}

omit [MeasurableSingletonClass A] in
theorem actual_reader (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) (n : ℕ) :
    Chain.Admissible ν ψ e freq τ (Q n) := by
  obtain ⟨ha,hb⟩ := u.calibrated L P (fun _ => id) n
  have hi := Tag.ideal_calibrated ν ψ f R h.continuous e freq (Chain.radius m L n)
  exact ⟨ha,Lookup.masked_repeated hν hS h hψ P freq g m z D L n,
    hi.bound ((hb.global 0).trans ((min_le_right _ _).trans (min_le_left _ _))) 0⟩

theorem supply (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D) (hm : 0 < m)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hη : ε ≤ η) (d₀ : ℕ) :
    ∀ᶠ n in l, ∀ j ≤ actual w N n, ∀ s ≤ j,
      let a := Depth.move (-(j:ℤ)) (n+s)
      a+j = n+s ∧ d₀ ≤ Chain.radius m L a ∧ (reader (Q a)).draw ν = U a ∧
      Chain.Admissible ν ψ e freq τ (Q a) ∧
      ∀ k, k+1 ≤ j → ∀ H' ≥ 4, (iterate Tip (Q a) k).output.Small H' (domain H') η := by
  have hmain := Contact.reserve L u hm hw hN hl hP hη
  have hr := Contact.passage hN hw (((Chain.radius_top hm L).mono_left hl).eventually_ge_atTop d₀)
  filter_upwards [hmain,hr] with n hn hr' j hj s hs
  intro a
  obtain ⟨ha,hq,_,hu⟩ := hn j hj s hs
  exact ⟨ha,(hr' j hj s hs).2 a le_rfl (Nat.le_add_right ..),hq,actual_reader L u a,hu⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target
end
