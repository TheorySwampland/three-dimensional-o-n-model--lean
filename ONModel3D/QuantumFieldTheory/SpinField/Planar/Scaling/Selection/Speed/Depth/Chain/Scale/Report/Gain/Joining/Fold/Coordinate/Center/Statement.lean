module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Sum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Test
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Coordinate.Center.Extract

/-! Interpolate the centered estimate from the original signed panel without conditioning the signed coefficients. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center

open Finset PowerSeries WordJet WordJet.Refine WordJet.Shield
open UniqueCFT.Report (Law)
open Marginal
open scoped Classical

variable {Ω I : Type} [Fintype Ω] {k : ℕ}
    {f W : Ω → Direction} {F V : ℝ → Ω → Direction}

open Reference
open Meet.Taylor (table)
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (extract)
open Actual.Update (Layers)
open Actual.Jet (Laws)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X] {q : Letters A}
    {N M s v i : ℕ} {U : Reference.Expansion ℕ A X} {x : X}
    {q₀ : ℕ → ℕ → Letters A} {κ : ℝ} {S : ℕ → ℕ}
    {hκ : 0 < κ} {hq₀ : ∀ s i, Lower (q₀ s i) κ} {G : Laws A X S}
    {hM : M ≤ S v} {γ : ℝ → X}

variable {r : ℕ} {δ : ℝ} {H : ℕ → Layers A} {Y : ℝ → ℕ → Layers A}
    {hq : ∀ S y, 0 < entries q S y}

def Ticket (q : Letters A) (hq : ∀ S y, 0 < entries q S y) (M : ℕ)
    (J : (Word A M → Direction) → Direction) (H : ℕ → Layers A)
    (k r : ℕ) (δ : ℝ) : Prop :=
  ∀ D ≥ (1:ℝ), ∀ g : Word A (M/2) → Direction,
    BoundedJet (table q hq (box (M/2))) k r D g →
    |coeff k (J (centeredTest (table q hq (box M)) (Shift.outer M) (Marginal.weight H M)
        (g ∘ extract (Nat.div_le_self M 2))))| ≤ D*δ

def Signed (U : Reference.Expansion ℕ A X) (s : ℕ) (x : X) (k : ℕ)
    (J : ℝ → (Word A M → Direction) → Direction) :=
  ∀ y : Word A M, Grade.linked k
    (PowerSeries.mk fun d => U (box M) y s d (fun _ => x),
      fun t => J t (fun z => C ((Pi.single y 1 : Word A M → ℝ) z)))

theorem test_link (hq : ∀ S y, 0 < entries q S y)
    (hw : ∀ y : Word A M, Grade.linked k
        (energySeries H M y,fun t => energySeries (Y t) M y))
    (g : Word A (M/2) → Direction) (z : Word A M) :
    Grade.linked k
      (centeredTest (table q hq (box M)) (Shift.outer M) (Marginal.weight H M)
        (g ∘ extract (Nat.div_le_self M 2)) z,
      fun t => centeredTest (table q hq (box M)) (Shift.outer M) (Marginal.weight (Y t) M)
        ((fun y => PowerSeries.rescale t (g y)) ∘ extract (Nat.div_le_self M 2)) z) :=
  residual _ _ _ (fun _ => scaled k _)
    (fun y => (hw y).tilt (energy_zero H M y) (fun t => energy_zero (Y t) M y))
    (weight_one H M) (fun t => weight_one (Y t) M)

set_option maxHeartbeats 800000 in
theorem centered
    (hs : Signed U s x k (fun t => Advance.panel_read hκ hq₀ G v (γ t) i hM))
    (hw : ∀ y : Word A M, Grade.linked k
        (energySeries H M y,fun t => energySeries (Y t) M y))
    (ht : ∀ n ≤ k, ∀ j : ℕ, j ≤ k^2 →
      Ticket q hq M (Advance.panel_read hκ hq₀ G v (γ j) i hM) (Y j) n r δ) :
    Shift.Centered q hq U s k x M H r (fee k*δ) := by
  intro D hD g hg p
  have hl := panel_link hq (γ := γ) hs (test_link hq hw g)
  refine extract_price hl ?_
  intro n hn j hj
  have hp : 1 ≤ (1+|(j:ℝ)|)^k := one_le_pow₀ (le_add_of_nonneg_right (abs_nonneg _))
  exact ht n hn j hj _ (one_le_mul_of_one_le_of_one_le hp hD) _ (bounded hg hn j)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Actual.Ancestor.Coordinate.Center
end
