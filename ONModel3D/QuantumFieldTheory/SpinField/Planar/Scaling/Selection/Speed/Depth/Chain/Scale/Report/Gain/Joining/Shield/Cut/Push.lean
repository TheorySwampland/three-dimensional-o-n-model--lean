module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Plane
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Deep

/-! Integrate the later private rows at fixed letters of the price
layer. This turns an arbitrary upper test into a finite function of
the price-layer vector, independent of the spin pattern. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

open MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)

namespace Physical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L : Experiment.Layout m}
    {A P S : Finset L.Index} {r r' : Experiment.Rows L B}
    {t : Balance.Track B ρ J b G}

open Experiment (PricesAt)
open Real (exp)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {Z : Finset Site}
    {k : ℕ} {p : PricesAt B m Z} {D : Finset ↥Z} {χ δ C : ℝ}
    {hν : IsFreeBoundaryState betaChi ν}

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

open LayerBridge.Exterior (read)

namespace Cut

variable {η : Pattern 2 L.region} {T : Type} {I : Finset T} {F : Slice L I}

def neutral (L : Experiment.Layout m) : Pattern 2 L.region :=
  fun i => Stress.Fixed.exterior 0 i.val

def transport (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (k : ℕ)
    (A : Finset L.Index) (f : (↥A → B) → ℝ) (y : ↥(plane L k) → B) :=
  let hr := complete (plane L k) (onto t)
  let K := Ordered.Fence.frozen (r.book t) (later L k) (neutral L) hr
  (K.law y).mean fun w => f (stopped A b
    (Ordered.patch (later L k) w (Function.surjInv hr y)))

theorem push (hl : L.Separate) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (p : PricesAt B m Z) (η : Pattern 2 L.region)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)
    (ha : ∀ i ∈ A, k+1 ≤ L.level i) (f : (↥A → B) → ℝ) :
    ((r.book t).law η).mean (marked p b k A f) =
      (testLaw ρ.kernel r η (plane L k)).mean (fun y => onPlane p hz y * transport t r k A f y) := by
  let P := plane L k
  let S := later L k
  let hr := complete P (onto t)
  let g (y : ↥P → B) (x : L.State B U) :=
    f (stopped A b (Ordered.patch S x (Function.surjInv hr y)))
  let d := fun w : L.State B U => onPlane p hz (stopped P b w)
  have h : (r.book t).Fence (earlier L k) S (stopped P b) := (split L k).fence
  have hg (y : ↥P → B) : Ordered.Uses S (g y) := by
    intro x z he
    refine congrArg (fun w => f (stopped A b w)) (funext fun i => ?_)
    by_cases hi : i ∈ S
    · simp only [Ordered.patch,ite_eq_left hi,he i hi]
    simp only [Ordered.patch,ite_eq_right hi]
  have hd : Ordered.Uses (earlier L k) d := fun _ _ he => congrArg (onPlane p hz) (h.reads _ _ he)
  have hm (x : L.State B U) :
      marked p b k A f x = d x * g (stopped P b x) x := by
    refine congrArg₂ (· * ·) (onPlane_eq p hz x).symm (congrArg f ?_)
    exact above ha (h.fixed hr _ _).symm (fun _ hi => (ite_eq_left hi).symm)
  have hc : (P : Set L.Index).Pairwise fun i j => Disjoint (below L i) (below L j) :=
    fun _ hi _ hj hn => below_apart hl ((mem_filter.mp hi).2.trans (mem_filter.mp hj).2.symm) hn
  rw [funext hm]
  exact ((h.feeds (neutral L) hr).post η hd g hg).trans
    ((independent hl t r η hc).image.mean (fun y => onPlane p hz y * transport t r k A f y))

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
