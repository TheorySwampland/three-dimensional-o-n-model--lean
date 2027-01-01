module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Combine
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Free.Stationary
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Group.Coeff
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Book.Linked
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Mark.Shift.Frame
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! Simultaneous identification of the local column and measured period in any calibrated invariant chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Critical Reference Reference.Action Reference.Action.Series
open Letter.Packet.Field
open Letter.Packet.Field.Low (Setup)
open Letter.Period (StationaryCoordinates)
open Letter.Center (reading)
open Meet.Restart.Layer (shiftMap)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open UniqueCFT.Rigidity.Arc (QuotientRing)
open Module MvPowerSeries Finset Filter
open Selection.Return.Local
open LocalTest (regular blend)
open Band (Spectrum)
open Smooth (Available Label Region Mesh sites separated positions columnLabel output outputKernel kernel batch)
open Product (indices groupedSeries joint)
open scoped Classical Topology

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {Q : FieldLaw 2} {Δ : ℝ} {m r : ℕ} {v : Model Q Δ m A}
    {s : Setup v r}
    (a : StationaryCoordinates v.K s.orthonormalBasis.toBasis
      (Letter.Center.Test.words v.estimates s.dynamics.Q) v.q s.dynamics.F)
    (M : ℕ)

local notation "R" => MvPowerSeries (Fin r) ℝ
local notation "Test" => Series (Fin r) (regular v.fixed)
local notation "B" => QuotientRing (Fin r) a.drift M
local notation "S" => shiftMap v.fixed v.homogeneous
local notation "b" => (width m:ℝ)

variable {p q : ℕ} {T : ℝ}


open _root_.UniqueCFT.Rigidity.Arc.QuotientRing (residue residue_nil)
open Letter.Period.Magnetic.Germ (WeakBound)
open Band (EnergyIndex levels)

local notation "ρ" => residue a.drift M a.experiment.zero
local notation "γ" => ((width m:ℝ)^3)

open Network.Flow (Fit Family Wide Tuning)
open Network.Flow.Mark (Space Exterior panel gram Chain Trace Book Linked observe)
open Network.Flow.Slot (Room Placement Local)
open Network.Flow.Joint.Change (array realArray power solution kernelMatrix weightedPanel localColumn)
open Network.Flow.Mark.Group (coeff coeff_fixed action)
open Letter.Period (Neutral)
open Letter.Period.Magnetic.Germ (sample)
open Recovery.Letter.Restart.Symmetry (Group3)
open Free (Fields)
open scoped Matrix

variable {κ ι τ : Type} [Fintype κ] [Fintype ι] [DecidableEq ι] [Fintype τ]

abbrev Retracts {J : Type} [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (L : Functional J) (D : DualMap κ J) :=
  ∀ y, gram F L (D y) = y

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {a} {α : ℝ} (u : Fields a α) (w : Neutral s) {F : Network.Flow.Frame κ}
    {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} {G : F.Solvable τ N r o V}
    {η : Wide} {q₀ : ℝ} (d : G.PeriodData)
    (P : (κ → ℝ) →L[ℝ] τ → ℝ) (S₀ : (τ → ℝ) →L[ℝ] κ → ℝ)
    (h : Room F q₀ η (F.ratio.val^3)) (p₀ : Placement F q₀)
    {x : (Fin r → ℝ) → Network.Table.Map F.Tone} (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hp : F.Paid N F.bound)

omit [MeasurableSpace κ] [DiscreteMeasurableSpace κ] [MeasurableSpace τ] [DiscreteMeasurableSpace τ] in
private theorem actual {Z : ι → MvPowerSeries ι ℝ} {k : ℕ}
    (L : Chain κ (Letter.Period.Separated.Quotient Z k) (Space (Letter.Period.Separated.Quotient Z k)))
    (U : (κ → ℝ) →L[ℝ] τ → ℝ) (V : (τ → ℝ) →L[ℝ] κ → ℝ)
    (he : Pole.Enclosed (J := Letter.Period.Separated.Quotient Z k) L
      (Network.Flow.Mark.Group.coeff (Letter.Period.Separated.Quotient Z k) V)
      (Network.Flow.Mark.Group.coeff (Letter.Period.Separated.Quotient Z k) U))
    (hi : ColumnFix (J := Letter.Period.Separated.Quotient Z k) L V) :
    Pole.Enclosed (J := Letter.Period.Separated.Quotient Z k) L (realArray Z k V) (realArray Z k U) ∧
      ∀ y g, action (Letter.Period.Separated.Quotient Z k) g (L.F (realArray Z k V *ᵥ y)) =
        L.F (realArray Z k V *ᵥ y) := by
  rw [real_coeff,real_coeff]
  exact ⟨he,hi⟩

section
variable
    (Z : Fin r → MvPowerSeries (Fin r) ℝ)
    (φ : QuotientRing (Fin r) a.drift M →ₐ[ℝ] Letter.Period.Separated.Quotient Z M)
    (hz : ∀ i, constantCoeff (Z i) = 0)
    {D : DualMap κ (Letter.Period.Separated.Quotient Z M)}
    (hD : ∀ y, gram (J := Letter.Period.Separated.Quotient Z M) F (u.read (J := Letter.Period.Separated.Quotient Z M) M φ) (D y) = y)
    {l : ℕ} (hl : 0 < l) (hd : F.ratio.val^l = (width m:ℝ)^F.long)
local notation "Q₀" => Letter.Period.Separated.Quotient Z M
local notation "π₀" => φ
local notation "σ₀" => Letter.Period.Separated.residue (M := M) hz
local notation "I₃" => EnergyIndex v 3 3
local notation "C₀" => panel (J := Q₀) F (u.read (J := Q₀) M φ) D hD
local notation "C₁" => weightedPanel («R» := Q₀) C₀ (F.ratio.val^3)
local notation "P₀" => realArray Z M P
local notation "R₀" => realArray Z M S₀
local notation "J₀" => realArray Z M d.project
local notation "W₀" => basis (J := Q₀) M u π₀ P₀ J₀ w F
local notation "A₀" => array Z M (power G η ∘ x)

set_option maxHeartbeats 3200000 in
include hp hx hx₀ hl hd in
private theorem assemble
    (hσ : ∀ y, (σ₀) (φ y) = ρ y) (hφ : u.Scales (J := Q₀) M φ)
    (hc : u.seed.Cubic) (hs : ∀ y, P (S₀ y) = y)
    (hP : G.fold = Network.Flow.Frame.array P) (hS : G.spread = Network.Flow.Frame.array S₀)
    (he : Pole.Enclosed (J := Q₀) C₀ (Network.Flow.Mark.Group.coeff Q₀ S₀) (Network.Flow.Mark.Group.coeff Q₀ P))
    (hi : ColumnFix (J := Q₀) C₀ S₀)
    {c : Book κ} (hc₀ : F.ends = c.ends) (ht : c.Printed (J := Q₀) (u.read (J := Q₀) M φ) D F ((Trace.jet Z M).diagram o η x))
    (hs₀ : Pole.Simple (fun j => Pole.realMatrix (J := Q₀) σ₀
      (kernelMatrix («R» := Q₀) C₁ P₀ R₀ j)) (Pole.realMatrix (J := Q₀) σ₀ J₀) l) :
    Identified (J := Q₀) (κ := κ) (τ := τ) (F := F) (D := D)
      M u w π₀ P₀ J₀ c l A₀ (motion (J := Q₀) M φ w)
      (fun O j => sample Z M (fun z =>
        observe h o x O z (localColumn G h p₀ S₀ (x z) (Pi.single j 1)))) := by
  let _ := Pole.finite Z M
  have hdil := Fields.dilation (J := Q₀) (φ := φ) (M := M) u hφ F.ratio
  have ht₀ := channels (κ := κ) (τ := τ) (ι := Fin r) (D := D) (G := G)
    (r := r) (l := l) (c := c) (z := φ (u.charge M F.ratio.val⁻¹))
    d P S₀ h p₀ hx hx₀ hp Z M (u.read (J := Q₀) M φ) hD hz hl
    hP hS hc₀ ht hdil hs₀

  have hv := actual (ι := Fin r) (Z := Z) (k := M) C₀ P S₀ he hi
  have step := identify (J := Q₀) (κ := κ) (τ := τ) (φ := φ) (F := F) (D := D) M u w
  refine step (c := c) (l := l)
    (X := array Z M (solution G η ∘ x)) («A₀» := A₀)
    (Y := fun O j => sample Z M (fun z =>
      observe h o x O z (localColumn G h p₀ S₀ (x z) (Pi.single j 1)))) ?_
    P₀ R₀ J₀ h.fit hl hd σ₀ hσ hc (real_retract (P := P) (S₀ := S₀) Z M hs) hv.1 hv.2
    (motion (J := Q₀) M φ w) rfl ?_
  all_goals assumption

end

variable
    {D : DualMap κ (Letter.Period.Separated.Quotient a.drift M)}
    (hD : Retracts (J := Letter.Period.Separated.Quotient a.drift M) F (u.jet M) D)
    {l : ℕ} (hl : 0 < l) (hd : F.ratio.val^l = (width m:ℝ)^F.long)
local notation "Q₀" => Letter.Period.Separated.Quotient a.drift M
local notation "π₀" => Letter.Period.Separated.project a.drift M
local notation "σ₀" => Letter.Period.Separated.residue (M := M) a.experiment.zero
local notation "I₃" => EnergyIndex v 3 3
local notation "C₀" => panel (J := Q₀) F (u.jet M) D hD
local notation "C₁" => weightedPanel («R» := Q₀) C₀ (F.ratio.val^3)
local notation "P₀" => realArray a.drift M P
local notation "R₀" => realArray a.drift M S₀
local notation "J₀" => realArray a.drift M d.project
local notation "W₀" => basis (J := Q₀) M u π₀ P₀ J₀ w F
local notation "A₀" => array a.drift M (power G η ∘ x)

private theorem measured_eq :
    1 + a.measured M w.increment = motion (J := Q₀) M π₀ w := by
  rfl

set_option maxHeartbeats 3200000 in
include hp hx hx₀ hl hd in
theorem chart (hc : u.seed.Cubic) (hs : ∀ y, P (S₀ y) = y)
    (hP : G.fold = Network.Flow.Frame.array P) (hS : G.spread = Network.Flow.Frame.array S₀)
    (he : Pole.Enclosed (J := Q₀) C₀ (Network.Flow.Mark.Group.coeff Q₀ S₀) (Network.Flow.Mark.Group.coeff Q₀ P))
    (hi : ColumnFix (J := Q₀) C₀ S₀)
    {c : Book κ} (hc₀ : F.ends = c.ends) (ht : c.Printed (J := Q₀) (u.jet M) D F ((Trace.jet a.drift M).diagram o η x))
    (hs₀ : Pole.Simple (fun j => Pole.realMatrix (J := Q₀) σ₀
      (kernelMatrix («R» := Q₀) C₁ P₀ R₀ j)) (Pole.realMatrix (J := Q₀) σ₀ J₀) l) :
    Identified (J := Q₀) (κ := κ) (τ := τ) (F := F) (D := D)
      M u w π₀ P₀ J₀ c l A₀ (1 + a.measured M w.increment)
      (fun O j => sample a.drift M (fun z =>
        observe h o x O z (localColumn G h p₀ S₀ (x z) (Pi.single j 1)))) := by
  have ho := assemble (D := D) (G := G) (c := c) M u w d P S₀ h p₀ hx hx₀ hp
    a.drift π₀ a.experiment.zero hD hl hd
    (Letter.Period.Separated.residue_project (M := M) a.experiment.zero)
    (u.projected M) hc hs hP hS he hi hc₀ ht hs₀
  rw [measured_eq M w]
  exact ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
