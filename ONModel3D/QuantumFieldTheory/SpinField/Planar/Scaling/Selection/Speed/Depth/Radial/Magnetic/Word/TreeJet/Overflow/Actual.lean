module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Leaf.Hypothesis
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Measured

/-! The true reference panel obeys the exceptional mass estimate uniformly up to the physical cutoff. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow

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

open Magnetic.Word.Contact (Words marks Realization Restoring)
open Magnetic.Word.Geometry (scene Ready)
open Finset Real
open Survey (panel shell thickness)
open Meet.Mixing (mean)

local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x


set_option maxHeartbeats 1350000 in
theorem actual (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hf : Magnet.Correct ν ψ e freq τ)
    (hm : F.period = (width m:ℝ)) (hG : 8 ≤ G) (hα : 0 ≤ α) (hGα : 16 ≤ (G:ℝ)*α)
    (hw : Meet.PositiveScale l w) (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hζ : 0 < ζ) (s : ℕ)
    (hτ : b.unit.val ≤ 1) :
    ∃ C ≥ (1:ℝ), ∃ C₀ ≥ (1:ℝ), ∃ c > (0:ℝ),
      Contact.Overflow K Y mark (fun n i => U (Depth.move i (n+s))) l F b
        (Meet.Weight.threshold w N) (Meet.Weight.actual w N) α C C₀ c := by
  have hwidth : 1 < (width m:ℝ) := F.period_gt.trans_eq hm
  have hm' : 1 < width m := by exact_mod_cast hwidth
  have hm₀ : 0 < m := by unfold width at hm'; omega
  obtain ⟨d₀,_,C₀,h₀,c,hc,hpass⟩ := window hν H hm' hG hf
  obtain ⟨C,hC,hparcel⟩ := Contact.parcels F hm H hτ hα (by omega : 0 < G) hGα 0
  obtain ⟨C',hC',hj⟩ := Contact.enlarge (F := F)
    (hpass.and (eventually_ge_atTop (s+1))) hC
  refine ⟨C',hC.trans hC',C₀,h₀,c,hc,?_⟩
  filter_upwards [Target.supply L u hm₀ hw hN hl hP le_rfl d₀] with n hn y _ j hj' v hready
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj'
  have h₁ := hparcel y j ((Layer.later (F.size_nonneg y) hC').trans hlo) v hready
  obtain ⟨h₂,h₃⟩ := hj y j hlo
  obtain ⟨_,h₅,h₆,h₇,_⟩ := hn j hhi s (by omega)
  rw [← h₆]
  exact h₂ _ h₅ h₇ h₁ ζ hζ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow
end
