module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Pole.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Reading
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Residue
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Joint.Change.Decay

/-! The measured inverse period and column form a regular feedback problem. Every linked external word satisfies the separate probe equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole

open Network.Flow (Channel)
open Filter Finset
open scoped Topology Ring InnerProductSpace


open Network Network.Flow
open Network.Flow.Joint.Change (array realArray power solution kernelMatrix weightedPanel localColumn)
open Letter.Period.Magnetic.Germ (sample)
open Slot (Room Placement Local)
open Mark (Trace Linked panel gram observe)
open scoped Matrix Classical
open Module

variable {ι κ τ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [MeasurableSpace κ]
    [DiscreteMeasurableSpace κ] [Fintype τ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {r : ℕ} {F : Network.Flow.Frame κ} {o : F.Tables} {V : Family → ℝ}
    {s : F.Solvable τ N r o V} {u : Wide} {q : ℝ} (d : s.PeriodData)
    (h : Room F q u (F.ratio.val^3)) (p : Placement F q)
    (S : (τ → ℝ) →L[ℝ] κ → ℝ) {P : (κ → ℝ) →L[ℝ] τ → ℝ}
    {x : (ι → ℝ) → Table.Map F.Tone} (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o u.width)
    (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (hp : F.Paid N F.bound)

local notation "Q₀" => Separated.Quotient Z M
local notation "t" => Trace.jet Z M

include d h hx hx₀ hp


variable {L : Mark.Space (Separated.Quotient Z M) →ₗ[(Separated.Quotient Z M)] (Separated.Quotient Z M)} {D : Module.End (Separated.Quotient Z M) (κ → (Separated.Quotient Z M))}
    {hd : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y}
    {O : Family} {U : Local F q → Mark.Space (Separated.Quotient Z M)} {φ : Mark.Space (Separated.Quotient Z M) →ₗ[(Separated.Quotient Z M)] (Separated.Quotient Z M)}
    (hb : Linked (J := Separated.Quotient Z M) L p (panel (J := Separated.Quotient Z M) F L D hd)
      ((Trace.jet Z M).diagram o u x) U O φ)
local notation "C₀" => weightedPanel (R := Separated.Quotient Z M) (panel (J := Q₀) F L D hd) (F.ratio.val^3)
local notation "X₀" => array Z M (solution s u ∘ x)
local notation "A₀" => array Z M (power s u ∘ x)
local notation "S₀" => realArray Z M S
local notation "P₀" => realArray Z M P

include hb

set_option maxHeartbeats 1100000 in
theorem regular (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    (hP : s.fold = Network.Flow.Frame.array P) (hS : s.spread = Network.Flow.Frame.array S) {l : ℕ} (hl : l ≠ 0)
    (hs : Simple (fun j => realMatrix (J := Q₀) (Separated.residue hz)
      (kernelMatrix (R := Q₀) C₀ P₀ S₀ j))
      (realMatrix (J := Q₀) (Separated.residue hz) (realArray Z M d.project)) l) :
    ∃ T, Regular (J := Q₀) (Separated.residue hz) l (realArray Z M d.project)
      (step C₀ (row C₀ P₀) S₀) X₀ A₀ T := by
  have hr := Joint.Change.power_residue Z M d hx₀ hz
  obtain ⟨T,hT⟩ := invert (J := Q₀) (nil Z M hz) hr
  refine ⟨T,hl,⟨_,nil Z M hz⟩,hr,hT,Joint.Change.normalized Z M d hx₀ hx,?_,hs,?_⟩
  · exact Joint.Change.matrix_decay s h p S hx hx₀ Z M hp hb hP hS
  exact resolve (J := Q₀) C₀ S₀ P₀ X₀
    (Joint.Change.fixed_sum d h p S hx hx₀ Z M hp hb hP hS)

set_option maxHeartbeats 900000 in
theorem measured :
    Decays (J := Q₀) (step C₀ (probe φ) S₀) ∧
      Resolves (J := Q₀) (step C₀ (probe φ) S₀) X₀ A₀
        (probeMatrix fun j => sample Z M (fun z =>
          observe h o x O z (localColumn s h p S (x z) (Pi.single j 1)))) := by
  constructor
  · intro _ j μ
    exact Joint.Change.row_decay s h p S hx hx₀ Z M hp hb j μ
  exact resolve_external (J := Q₀) C₀ S₀ X₀ (Joint.Change.edge_sum d h p S hx hx₀ Z M hp hb)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Pole
end
