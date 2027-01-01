module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Chain.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Insertion.Annulus.Meter

/-! Combine the two opposite half-region limits with the whole-space
variation of the inverse at the chosen mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain

open Network Network.Flow
open Network.Flow.Mark (Book Space word token)
open Network.Flow.Mark.Book (sphere)
open QFTInfra.Foundation (Point radius)
open Insertion.Tree (Branch Template)
open Insertion.Tree.Route (packet hit)
open Finset
open scoped Classical
variable {κ J : Type} [Fintype κ] [CommRing J] [Algebra ℝ J]
    (F : Network.Flow.Frame κ) (b : Book κ) (L H : Space J →ₗ[J] J) (D : Module.End J (κ → J))
    (t : Sphere → Template (Space J) J κ)
    (y : Point 2) (g : Sphere)
local notation "E" => Space J
local notation "R₀" => Branch (Space J) Sphere

open Insertion.Tree.Route (sample physical)
open Insertion.Tree (evaluates forest)
open Network.Flow.Mark.Tree (nodes nodes_join)
open Network.Flow.Room
variable (D₁ : Matrix κ κ J) {w O v : Family} {F g} (hf : Fit F)
local notation "T" => physical b L H D D₁
local notation "R" => sample b L H D D₁ y F

open Insertion.Tree.Route (exterior upper_physical lower_physical)
open Insertion.Tree (Context)
variable {n : ℕ} {a : Fin w.1} (hc : Cut F.protect F.ratio.val w g n a) (he : F.ends = b.ends)
local notation "S" => Fin F.ends.count
local notation "P" => Fin F.ends.count × Fin F.ends.count
local notation "R₁" => Template.read L H
local notation "Z" => root b L H D y D₁ (F := F)
local notation "C" => clamp F (Book.entry D)


open UniqueCFT.Rigidity.Profile (Vector)
open Insertion.Weak (Approach)
open Stress.Geometry (continuous_radius)
open Filter MeasureTheory
open Flow.Joint.Density (wing)
open Motor (capped)

variable {D₀ : Matrix κ κ J} {H₀ : ℕ → Vector → Matrix κ κ J}

theorem clamp_limit (hC : ∀ i j, Approach Set.univ (fun l y => H₀ l y i j) (D₀ i j))
    (F : Network.Flow.Frame κ) (q : Fin F.ends.count × Fin F.ends.count) :
    Approach Set.univ (fun l y => clamp F (H₀ l y) q) (clamp F D₀ q) := by
  unfold clamp
  exact Approach.sum Finset.univ (fun j _ =>
    (Approach.sum Finset.univ (fun i _ =>
      (hC i j).right (algebraMap ℝ J (F.ends.right i q.2)))).right
        (algebraMap ℝ J (F.ends.left j q.1)))

theorem hit_set (a : Sphere) (k : Bool) :
    MeasurableSet {y : Vector | hit y a = !k} := by
  have h : MeasurableSet {y : Vector | radius (y-a.1) < a.2.val} :=
    measurableSet_lt (continuous_radius.comp (continuous_id.sub continuous_const)).measurable
      measurable_const
  cases k
  · simpa only [hit,Bool.not_false,decide_eq_true_eq] using h
  simpa only [hit,Bool.not_true,decide_eq_false_iff_not,Set.compl_ofPred] using h.compl

theorem shifted {f : ℕ → Vector → J} {z : J} {a : Sphere} {k : Bool}
    (hs : Approach {y | hit y a = !k} f z) (d : J) :
    Approach Set.univ (fun l y => -(d * (if hit y a = !k then f l y else 0))) (-(d*z)) := by
  rw [← neg_mul d z]
  refine ((hs.indicator (hit_set a k)).left (-d)).congr
    (Eventually.of_forall fun l => ae_of_all _ fun y => ?_)
  by_cases hy : hit y a = !k <;> simp [hy]

variable {Y : Family → J} {K : ℕ → Vector → Space J →ₗ[J] J} {m : ℕ}
    {B : Bool → Fin F.ends.count → J}

local notation "s₀" => markSphere F.ratio w m
local notation "f₀" => (fun k i => capped F k i (wing F w m k))
local notation "z₀" => (fun k i => Y (f₀ k i))

include hf he in
theorem edge_limit (hy : b.Printed L D F Y) (hp : Slot.Placement F (1/3))
    (hw : Proper F w) (hm : IsMark w m)
    (hC : ∀ i j, Approach Set.univ (fun l y => H₀ l y i j) (D₀ i j))
    (hs : ∀ k i, Approach {y | hit y (s₀) = !k}
      (fun l y => root b L (K l y) D y (H₀ l y) (F := F) (f₀ k i)) (B k i)) :
    Approach Set.univ (fun l y => (Template.read L (K l y)).edge
      (sample b L (K l y) D (H₀ l y) y F w) (s₀))
      (∑ q : P, (-(z₀ true q.1 * C q * B false q.2) +
        -(z₀ false q.2 * C q * B true q.1) +
        z₀ true q.1 * z₀ false q.2 * clamp F D₀ q)) := by
  have hq (q : P) := ((shifted (hs false q.2) (z₀ true q.1 * C q)).add
    (shifted (hs true q.1) (z₀ false q.2 * C q))).add
      ((clamp_limit hC F q).left (z₀ true q.1 * z₀ false q.2))
  have hsum := Approach.sum Finset.univ (fun q _ => hq q)
  refine hsum.congr (Eventually.of_forall fun l => ae_of_all _ fun y => ?_)
  exact (seam_mark b L (K l y) D y (H₀ l y) hf he hy hp hw hm).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Insertion.Chain
end
