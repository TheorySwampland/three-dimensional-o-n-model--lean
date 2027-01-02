module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Covariance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Recorded
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Visit

/-! On either side of the parent update, read an arbitrary real test against the actual insertion in the coordinates of the original visit. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross

open Critical Filter Finset Reference PowerSeries WordJet
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Reading (positive)
open Meet.Resolvent (Sequence)
open Actual Potential
open Actual.Ancestor
open Actual.Ancestor.Insert (pair before after)
open Recovery.Layer.Band.Tree (combine extract le_combine)
open Selection.Letter.Packet.Field (Model)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Recovery.Letter (Word)
open Real (exp)
open scoped Classical Topology

variable {A X I : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    [Fintype I] [FiniteDimensional ℝ X] {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w J : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Word A m)} {f : ℕ → Update.Layers A}
    {S : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {p : Potential.Profile v g w Z D hκ r f S χ} {B : OrthonormalBasis I ℝ X}
    (d : Directions p B)
    {R : ℕ → FormalMultilinearSeries ℝ X (Sequence (X × Test.Dual A))}
    {U : ℤ → Reference.Expansion ℕ A X} {s j n k t : ℕ} {x y : X}

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

local notation "H" => measured_rows (Jet.row p.R p.F)
local notation "Q₀" => fun t => Test.sample (Z t) (positive (p.hz t) hκ)
local notation "U₀" => fun t => Panel.localWords (Meet.Reading.Sample.law ((Q₀) t)) (H t)
local notation "θ" => fun (s j : ℕ) => Actual.Window.direction R (fun _ => -(j:ℤ)) s
local notation "t₀" => fun (s j : ℕ) => move (-(j:ℤ)) s

def Visible (p : Potential.Profile v g w Z D hκ r f S χ) (k t : ℕ) : Prop :=
  ∀ {n : ℕ} (hn : n ≤ S t) (x : X) (a : Reverse.Test A n) (u : Word A n → Direction)
      (i : ℕ), i ≤ k →
    coeff i (pair (Lag.read (Panel.localWords (Test.sample (Z t) (positive (p.hz t) hκ)).law
      (measured_rows (Jet.row p.R p.F) t)) 0 0 x) a u) =
      coeff i (pair (Advance.panel_read hκ p.lower p.F t x (p.R t) hn) a u)

omit [Fintype I] in
theorem visible (p : Potential.Profile v g w Z D hκ r f S χ) (k : ℕ) :
    ∀ᶠ t in g, Visible p k t := by
  filter_upwards [Panel.shows p k,p.geometry.positions] with t ht hp n hn x a u i hi
  have hq : Z t = p.q t (p.R t) := congrArg Z hp.symm
  have he : Update.average (Test.sample (Z t) (positive (p.hz t) hκ)).positive (S t) =
      Update.average (positive (p.lower t (p.R t)) hκ) (S t) := by
    have h : ∀ {q₁ q₂ : Letters A} (a : ∀ S z, 0 < entries q₁ S z)
        (b : ∀ S z, 0 < entries q₂ S z), q₁ = q₂ →
        Update.average a (S t) = Update.average b (S t) := by
      intro q₁ q₂ a b e
      subst q₂
      rfl
    exact h _ _ hq
  have hh := ht.pair (Test.sample (Z t) (positive (p.hz t) hκ)) x a u Subset.rfl hn 0 i hi
  rw [he] at hh
  exact hh

theorem displayed (hR : ∀ s, R s 0 = 0)
    (ht : (t₀) s j = t) (ha : Panel.Same ((θ) s j) U ((U₀) t) s j)
    (hv : Visible p k t) (hn : n ≤ S t)
    (a : Reverse.Test A n) (u : Word A n → Word A (j^2))
    (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {o : ℕ} (ho : o ≤ k) :
    coeff o (pair (Lag.read U s j x) a (Lag.charge d R s j x y ∘ u)) =
      coeff o (pull B.toBasis ((θ) s j) (fun i z =>
        pair (Advance.panel_read hκ p.lower p.F t z (p.R t) hn) a
          (Cell.value hκ p.lower (d.columnAt (B i)) t z (p.R t) (j^2) ∘ u)) x y) := by
  subst t
  let G := fun i z w => fieldSeries d s j (u w) i z
  have hh := covariance_pull B.toBasis ha (Actual.Window.direction_zero hR _ _) a
    G (fun i w => Lag.field_graded d s j (u w) i) x y
  refine (congrArg (coeff o) hh).trans ?_
  apply pull_coeff B.toBasis _ hx hy ho
  intro i b hb z _
  exact hv hn z a (G i z) b hb

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
