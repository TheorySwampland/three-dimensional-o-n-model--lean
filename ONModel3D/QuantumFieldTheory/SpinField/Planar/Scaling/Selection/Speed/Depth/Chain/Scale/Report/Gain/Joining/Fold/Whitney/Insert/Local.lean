module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Rebased

/-! Separate the unnormalized covariance at a single lower layer. It is measured on the original finite box before the direction and the reference are transported. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert

open Critical Filter Reference PowerSeries WordJet
open Meet.Reading (positive Hilbert)
open Lag (sites core product)
open Lag.Panel (localWords field)
open Actual.Ancestor.Insert (pair)
open Meet.Resolvent (Sequence)
open Actual Potential
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open scoped Classical

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g : Filter ℕ} {w : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    (mark : Fin 2 → A → ℝ) (u : List Signal.Mark)

set_option maxHeartbeats 1450000
set_option maxRecDepth 4096

open Actual.Ancestor Meet
open Meet.Reading (project)
open Potential.Posterior (crop)

local notation "G₀" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "W₀" => fun t => localWords (Meet.Reading.Sample.law ((Q₀) t)) (G₀ t)

def raw (t j : ℕ) (i : I) (x : X) : Direction :=
  pair (Lag.read (W₀ t) 0 j x) (product j u mark)
    (fun a => field d t j (core j u a) i x)

theorem graded (t j : ℕ) (i : I) : Arm.Graded (raw d mark u t j i) := by
  unfold raw pair
  have h (a) := Lag.Panel.field_graded d t j (core j u a) i
  refine Arm.Graded.sub (Arm.Graded.mul ?_ ?_) (Arm.Graded.mul ?_ ?_)
  · exact Lag.read_graded _ 0 j fun a => (h a).mul (Arm.Graded.constant _)
  · exact Lag.read_graded _ 0 j fun _ => Arm.Graded.one
  · exact Lag.read_graded _ 0 j h
  · exact Lag.read_graded _ 0 j fun _ => Arm.Graded.constant _

theorem measured (k : ℕ) :
    ∀ᶠ t in g, ∀ u : List Signal.Mark, ∀ {j n : ℕ} (hn : n ≤ S t) (hj : j^2 ≤ n)
      (hi : sites j u ⊆ box n) (i : I) (x : X) (b : ℕ), b ≤ k →
      coeff b (raw d mark u t j i x) =
      coeff b (pair (Advance.panel_read hκ p.lower p.F t x (p.R t) hn)
        (product j u mark ∘ project hi)
        (crop hj (Cell.value hκ p.lower (d.columnAt (B i)) t x (p.R t) (j^2)))) := by
  filter_upwards [Lag.Panel.shows p k,p.geometry.positions] with t ht hp u j n hn hj hi i x b hb
  have hq : Z t = p.q t (p.R t) := congrArg Z hp.symm
  have he : Update.average ((Q₀) t).positive (S t) =
      Update.average (positive (p.lower t (p.R t)) hκ) (S t) := by
    have h : ∀ {q₁ q₂ : Letters A} (a : ∀ S z, 0 < entries q₁ S z)
        (b : ∀ S z, 0 < entries q₂ S z), q₁ = q₂ →
        Update.average a (S t) = Update.average b (S t) := by
      intro q₁ q₂ a b e
      subst q₂
      rfl
    exact h _ _ hq
  have hh := ht.pair ((Q₀) t) x (product j u mark)
    (fun a => field d t j (core j u a) i x) hi hn j b hb
  rw [he] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Whitney.Insert
end
