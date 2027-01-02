module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Panel.Product
import Mathlib.Tactic.Ring

/-! Move a common scalar mark amplitude into the formal reference while preserving the original normalized measurement. Only the raw signs enter bounded testing. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel

open Filter Finset MeasureTheory NonGaussian Reference Asymptotics
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Selection.Speed.Depth.Radial.Magnetic.Actual
open Critical
open Meet (window PositiveScale)
open Meet.Reading (positive Hilbert)
open Recovery.Layer.Band.Tree (combine le_combine)
open Chain.Scale.Report.Gain.Carrier.Balance (display)
open Chain.Scale.Report.Gain.Carrier.Tier (Route)
open Selection.Letter.Packet.Field (Model)
open Actual.Ancestor
open Actual.Ancestor.Shift.Scale (radius)
open Actual.Ancestor.Coordinate.Center (Native)
open Actual.Jet (Fields Laws)
open Real (exp)
open scoped Classical RealInnerProductSpace Topology

variable {A X : Type} [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A]
    [MeasurableSpace A] [BorelSpace A] [NormedAddCommGroup X] [InnerProductSpace ℝ X]
    {m : ℕ} {Q : FieldLaw 2} {Δ : ℝ} {v : Model Q Δ m A}
    {g l : Filter ℕ} {w α : ℕ → ℝ} {Z : ℕ → Letters A} {D : Detector A X}
    {κ : ℝ} {hκ : 0 < κ} {r : Route A (Recovery.Letter.Word A m)} {f : ℕ → Update.Layers A}
    {S j : ℕ → ℕ} {χ : ∀ s, ℕ → X → Reverse.Row A (S s)}
    {I : Type} [Fintype I] {p : Potential.Profile v g w Z D hκ r f S χ}
    {B : OrthonormalBasis I ℝ X}

set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

open WordJet (testNorm Direction)
open PowerSeries (coeff C)
open Potential
open Actual.Ancestor.Insert (before after)
open Reverse (Test)



variable [FiniteDimensional ℝ X] (d : Directions p B) (z : ℝ)
    (a : Fin 2 → A → ℝ) (u : List Signal.Mark)

def scaled (z : ℝ) (a : Fin 2 → A → ℝ) (i : Fin 2) (x : A) : ℝ :=
  z * a i x

omit [Fintype A] [Nonempty A] [TopologicalSpace A] [DiscreteTopology A] [MeasurableSpace A] [BorelSpace A] in
theorem scaled_product (j : ℕ) (x : ↥(sites j u) → A) :
    product j u (scaled z a) x = z ^ u.length * product j u a x := by
  simp only [product,scaled,Finset.prod_mul_distrib,Finset.prod_const,
    Finset.card_univ,Survey.Index,Fintype.card_fin]

open Actual.Ancestor.Insert (pair)
open Advance (panel_read)

omit [FiniteDimensional ℝ X] in
theorem panel_scalar (t : ℕ) (x : X) {n : ℕ} (hn : n ≤ S t)
    (f : Test A n) (g : Recovery.Letter.Word A n → Direction) :
    pair (panel_read hκ p.lower p.F t x (p.R t) hn) (fun v => z * f v) g =
      C z * pair (panel_read hκ p.lower p.F t x (p.R t) hn) f g := by
  let L := panel_read hκ p.lower p.F t x (p.R t) hn
  have he (b : Recovery.Letter.Word A n → Direction) :
      L (fun y => C z * b y) = C z * L b := by
    unfold L panel_read Advance.weighted
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _
  change pair L _ _ = _ * pair L _ _
  simp only [pair,map_mul]
  simp_rw [mul_left_comm (g _) (C z)]
  rw [he,he]
  ring

def normalized (p : Potential.Profile v g w Z D hκ r f S χ) (z : ℝ)
    (a : Fin 2 → A → ℝ) (u : List Signal.Mark) (t : ℕ) (x : X) :=
  C (z ^ u.length) * reference p (scaled z a) u t x

theorem measured_scaled (k : ℕ) :
    ∀ᶠ t in g, ∀ u : List Signal.Mark, ∀ {j n : ℕ} (hn : n ≤ S t) (hj : j^2 ≤ n)
      (hi : sites j u ⊆ box n) (i : I) (x : X) (b : ℕ), b ≤ k →
      coeff b (recorded d (scaled z a) u t j i x) =
      coeff b (pair (panel_read hκ p.lower p.F t x (p.R t) hn)
        (product j u a ∘ Meet.Reading.project hi)
        (Posterior.crop hj (Cell.value hκ p.lower (d.columnAt (B i)) t x (p.R t) (j^2))) *
        normalized p z a u t x) := by
  filter_upwards [recorded_uniform d (scaled z a) k] with t ht u j n hn hj hi i x b hb
  rw [ht u hn hj hi i x b hb]
  have he : product j u (scaled z a) ∘ Meet.Reading.project hi =
      fun y => z ^ u.length * (product j u a ∘ Meet.Reading.project hi) y :=
    funext fun _ => scaled_product z a u j _
  rw [he,panel_scalar (p := p),normalized,mul_assoc,mul_left_comm (C _)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Panel
end
