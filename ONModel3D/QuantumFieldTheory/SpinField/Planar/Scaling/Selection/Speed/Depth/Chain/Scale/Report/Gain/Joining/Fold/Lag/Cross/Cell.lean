module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Cross.Display
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Children

/-! Sum all translated unnormalized covariances in one parent block before making the update. The parent test is common to every translated insertion. -/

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

open Actual.Update.Ring (combine_mono)
open Chain.Scale.Report.Gain.Carrier.Balance (crop move_inside child_room)

def place (hu : j^2 ≤ n) (c : ↥(box m)) (z : Word A (combine n m)) : Word A (j^2) :=
  crop (move_inside c.property (child_room m (j^2))) (extract (combine_mono m hu) z)

def source {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {K : Channel (width m) A} (hc : Meet.Mixing.Interior K) (U : ℤ → Reference.Expansion ℕ A X)
    (s j : ℕ) (x : X) (V : Word A (j^2) → Direction) (hu : j^2 ≤ n)
    (a : Reverse.Test A n) (c : ↥(box m)) : Direction :=
  pair (Lag.read U s j x) (fun z => (Posterior.channel hc n z).mean a) (V ∘ place hu c)

def target {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (U : ℤ → Reference.Expansion ℕ A X)
    (s j : ℕ) (x : X) (V : Word A (j^2) → Direction) (hu : j^2 ≤ n)
    (a : Reverse.Test A n) : Direction :=
  pair (Lag.read U s j x) a (Posterior.crop hu V)

theorem pull_total {α : Type} [Fintype α] (b : Module.Basis I ℝ X)
    (T : FormalMultilinearSeries ℝ X X) (G : α → I → X → Direction) (x y : X) :
    (∑ c, pull b T (G c) x y) = pull b T (fun i z => ∑ c, G c i z) x y := by
  have he (f g : X → Direction) : replace T (f+g) x = replace T f x + replace T g x := by
    have h := Panel.replace_sub T (f+g) g x
    rw [add_sub_cancel_right] at h
    exact (sub_eq_iff_eq_add.mp h.symm)
  let L : (I → X → Direction) →+ Direction :=
    AddMonoidHom.mk' (fun f => pull b T f x y) (by
      intro f g
      rw [pull,pull,pull,← sum_add_distrib]
      refine sum_congr rfl fun i _ => ?_
      rw [← add_mul]
      exact congrArg (· * _) (he (f i) (g i)))
  change (∑ c, L (G c)) = L _
  rw [← map_sum]
  congr 1
  funext i z
  simp only [Finset.sum_apply]

theorem source_coeff (hR : ∀ s, R s 0 = 0)
    (ht : (t₀) s j = t) (ha : Panel.Same ((θ) s j) U ((U₀) t) s j)
    (hv : Visible p k t) (hn : combine n m ≤ S t) (hu : j^2 ≤ n)
    (a : Reverse.Test A n) (hx : ‖x‖ ≤ 1) (hy : ‖y‖ ≤ 1) {o : ℕ} (ho : o ≤ k) :
    coeff o (∑ c, source v.interior U s j x (Lag.charge d R s j x y) hu a c) =
      coeff o (pull B.toBasis ((θ) s j) (fun i z =>
        before hκ p.lower v.interior p.F (d.columnAt (B i)) t z (p.R t) hn hu a) x y) := by
  let G := fun (c : ↥(box m)) (i : I) z =>
    inCell hκ p.lower v.interior p.F (d.columnAt (B i)) t z (p.R t) hn hu a c
  have he : (fun i z => before hκ p.lower v.interior p.F (d.columnAt (B i)) t z
      (p.R t) hn hu a) = (fun i z => ∑ c, G c i z) :=
    funext fun i => funext fun z => (inCell_sum ..).symm
  rw [he,← pull_total,map_sum,map_sum]
  refine sum_congr rfl fun c _ => ?_
  exact displayed d hR ht ha hv hn (fun z => (Posterior.channel v.interior n z).mean a)
    (place hu c) hx hy ho

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Cross
end
