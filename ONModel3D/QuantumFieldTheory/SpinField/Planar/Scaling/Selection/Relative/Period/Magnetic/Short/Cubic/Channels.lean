module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Short.Cubic.Real

/-! A printed table supplies a regular return equation and a
convergent probe equation for each supported exterior. This step is
independent of the magnetic realization of the table. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic

open Network.Flow (Family Wide Tuning)
open Network.Flow.Mark (Space panel gram Book Trace observe Dilates moment)
open Network.Flow.Slot (Placement Room)
open Network.Flow.Joint.Change (realArray array solution power weightedPanel kernelMatrix localColumn)
open Letter.Period.Magnetic.Germ (sample)
open Module
open scoped Matrix

variable {ι κ τ J : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [Fintype τ]
    {r : ℕ} {F : Network.Flow.Frame κ}

abbrev Functional (J : Type) [CommRing J] := Space J →ₗ[J] J

abbrev DualMap (κ J : Type) [CommRing J] := Module.End J (κ → J)

def Tested [CommRing J] [Algebra ℝ J]
    (L : Functional J) {D : DualMap κ J} (hD : ∀ y, gram F L (D y) = y)
    (c : Book κ) (σ : J →ₐ[ℝ] ℝ) (l : ℕ)
    (P : Matrix τ κ J) (S : Matrix κ τ J) (Z : Matrix (Fin r) τ J)
    (X : Matrix τ (Fin r) J) (A : Matrix (Fin r) (Fin r) J) (Y : Family → Fin r → J) : Prop :=
  let C := weightedPanel (panel F L D hD) (F.ratio.val^3)
  (∃ T, Pole.Regular σ l Z (Pole.step C (Pole.row C P) S) X A T) ∧
  ∀ O : Family, Book.Remote F O → ∀ V : Space J →ₗ[J] J,
    c.Socket L D (F := F) O V →
      Pole.Decays (Pole.step C (Pole.probe V) S) ∧
      Pole.Resolves (Pole.step C (Pole.probe V) S) X A (Pole.probeMatrix (Y O))

variable [MeasurableSpace κ] [DiscreteMeasurableSpace κ]
    [MeasurableSpace τ] [DiscreteMeasurableSpace τ]
    {N : Tuning κ} {o : F.Tables} {V : Family → ℝ} {G : F.Solvable τ N r o V}
    {η : Wide} {q : ℝ} (d : G.PeriodData)
    (P : (κ → ℝ) →L[ℝ] τ → ℝ) (S : (τ → ℝ) →L[ℝ] κ → ℝ)
    (h : Room F q η (F.ratio.val^3)) (p : Placement F q)
    {x : (ι → ℝ) → Network.Table.Map F.Tone} (hx : AnalyticAt ℝ x 0) (hx₀ : x 0 = F.slice o η.width)
    (hp : F.Paid N F.bound) (Z : ι → MvPowerSeries ι ℝ) (M : ℕ)
    (L : Functional (Separated.Quotient Z M))
    {D : DualMap κ (Separated.Quotient Z M)}
    (hD : ∀ y, gram (J := Separated.Quotient Z M) F L (D y) = y)

local notation "Q₀" => Separated.Quotient Z M
local notation "C₀" => panel (J := Q₀) F L D hD
local notation "C₁" => weightedPanel (R := Q₀) C₀ (F.ratio.val^3)
local notation "P₀" => realArray Z M P
local notation "R₀" => realArray Z M S
local notation "J₀" => realArray Z M d.project

include hx hx₀ hp in
set_option maxHeartbeats 3200000 in
theorem channels (hz : ∀ i, MvPowerSeries.constantCoeff (Z i) = 0)
    {l : ℕ} (hl : 0 < l)
    (hP : G.fold = Network.Flow.Frame.array P) (hS : G.spread = Network.Flow.Frame.array S)
    {c : Book κ} (hc : F.ends = c.ends)
    (ht : c.Printed (J := Q₀) L D F ((Trace.jet Z M).diagram o η x))
    {z : Q₀} (hd : Dilates (Network.Flow.Mark.moment (J := Q₀) L) F.ratio z)
    (hs : Pole.Simple (fun j => Pole.realMatrix (J := Q₀) (Separated.residue (M := M) hz)
      (kernelMatrix (R := Q₀) C₁ P₀ R₀ j)) (Pole.realMatrix (J := Q₀) (Separated.residue (M := M) hz) J₀) l) :
    Tested (κ := κ) (τ := τ) (r := r) (J := Q₀) (F := F) (D := D) L hD c (Separated.residue (M := M) hz) l P₀ R₀ J₀
      (array Z M (solution G η ∘ x)) (array Z M (power G η ∘ x))
      (fun O j => sample Z M (fun y =>
        observe h o x O y (localColumn G h p S (x y) (Pi.single j 1)))) := by
  have hb := Book.probe (J := Q₀) (L := L) (F := F) (D := D) (b := c) hc hD hd h p ht (k := 1) one_pos 0
  refine ⟨Pole.regular (P := P) (L := L) (D := D) (hd := hD) d h p S hx hx₀ Z M hp hb hz hP hS hl.ne' hs,?_⟩
  intro O ho V₀ hv
  have hv₀ := Book.link (J := Q₀) (L := L) (F := F) (D := D) (b := c) hc hD hd h p ht ho hv
  exact Pole.measured (L := L) (D := D) (hd := hD) d h p S hx hx₀ Z M hp hv₀

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Short.Cubic
end
