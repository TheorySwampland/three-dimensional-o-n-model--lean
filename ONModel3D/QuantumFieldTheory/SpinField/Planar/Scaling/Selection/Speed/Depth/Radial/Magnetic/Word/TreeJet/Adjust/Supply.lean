module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Target.Measured
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Overflow.Actual
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Select a real sensor and its two smallness bounds from one late physical visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust

open Filter Finset Real WordJet PowerSeries
open scoped Classical Topology



open Critical Filter MeasureTheory NonGaussian Stress Chain
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band (Tree domain)
open Recovery.Layer.Match Recovery.Letter Recovery.Letter.Restart
open Recovery.Layer.Band.Tree (combine extent iterate)
open Meet.Restart
open Chain.Scale.Report.Gain.Carrier (reader)
open Chain.Scale.Report.Gain.Carrier.Spin.Table (drawn)
open UniqueCFT.Report (Law)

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
open Survey (panel shell thickness)
open Meet.Mixing (mean)

local notation "time₀" => time (log (width L)) (log (width m))
local notation "Y" => fun j => shell m G (thickness 4 j)
local notation "mark" => fun i (x : A × Tag.Bits) => ζ * Tag.mark i x

theorem supply (u : Lookup.Rule hν hS h hψ freq δ τ g m z t D)
    (hm : F.period = (width m:ℝ)) (hw : Meet.PositiveScale l w)
    (hN : Common l w N) (hl : l ≤ atTop)
    (hP : ∀ᶠ n in l, P n) (hη : ε ≤ η) (d₀ a : ℕ) :
    ∀ᶠ n in l, ∀ j ∈ Icc a (actual w N n),
      ∃ L₁ ≥ d₀, ∃ V : Sensor (A × Tag.Bits) 0 L₁,
        (reader V).draw ν = U (Depth.move (-(j:ℤ)) (n+a)) ∧
        Chain.Admissible ν ψ e freq τ V ∧
        (spacing (time₀ (n+a))).val * width L₁ = (Signal.step F j).val ∧
        (∀ k, k+1 ≤ j → ∀ R ≥ 4, (iterate Tip V k).output.Small R (domain R) ε) ∧
        (∀ k, k+1 ≤ j → ∀ R ≥ 4, (iterate Tip V k).output.Small R (domain R) η) := by
  have hm' : 1 < width m := by exact_mod_cast F.period_gt.trans_eq hm
  have hf : 0 < m := by unfold width at hm'; omega
  filter_upwards [Target.supply L u hf hw hN hl hP le_rfl d₀,Target.supply L u hf hw hN hl hP hη d₀]
    with n h₁ h₂ j hj
  obtain ⟨hlo,hhi⟩ := mem_Icc.mp hj
  obtain ⟨he,hd,hr,ha,hk⟩ := h₁ j hhi a hlo
  have ht := Target.visit_mesh hm L (Depth.move (-(j:ℤ)) (n+a)) j
  rw [he] at ht
  exact ⟨_,hd,_,hr,ha,ht,hk,(h₂ j hhi a hlo).2.2.2.2⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.TreeJet.Adjust
end
