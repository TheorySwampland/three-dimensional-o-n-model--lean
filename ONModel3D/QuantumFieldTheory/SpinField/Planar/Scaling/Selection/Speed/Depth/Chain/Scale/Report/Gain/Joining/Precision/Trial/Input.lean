module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.First

/-! The whole observation on the first layer is tested against
a finite kernel on leaf words. The energy factors in numerator
and denominator are identical. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open LayerBridge.Exterior (read)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Joining.Experiment (Rows Layout Prices)
open scoped Classical

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {L : Layout m}

variable [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    (r : Rows L B) (t : Balance.Track B ρ J b G) (p : Prices L B)
    (hν : IsFreeBoundaryState betaChi ν)

open Recovery.Layer.Band.Tree (child)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open History (single origin)

variable {N : ℕ}

def initialRead (J : Word B m → Law U) (b : U → B)
    (h : box N ⊆ L.leaf) (g : Word B N → ℝ) (y : ↥L.leaf → Word B m) :=
  (Law.array fun z : ↥(box N) => J (y ⟨z.val,h z.property⟩)).mean (fun w => g (b ∘ w))

theorem initial_eq (h : box N ⊆ L.leaf) (g : Word B N → ℝ)
    (w : (r.volume t p hν).State) :
    (Law.array (((r.volume t p hν).frame J).localLaw N w)).mean (fun v => g (b ∘ v)) =
      initialRead J b h g (L.leaf.restrict (L.input w)) := by
  have he : ((r.volume t p hν).frame J).localLaw N w =
      (fun z : ↥(box N) => J (L.input w z.val)) := by
    funext z
    change J (L.input w (child 0 z.val (origin 0))) = J (L.input w z.val)
    simp [child,width,origin]
  rw [he]
  rfl

theorem sample_zero (h : box N ⊆ L.leaf) {g : Word B N → ℝ} (hg : ∀ x, |g x| ≤ 1) :
    sample (r.volume t p hν).experiment 0 (box N) g =
      measureLeaf ν r (fun y => priceLeaf p y * initialRead J b h g y) /
        measureLeaf ν r (priceLeaf p) := by
  have he := first_row (r.initial t p hν h) (g := fun w => g (b ∘ w)) (fun w => hg _)
  refine he.trans (Eq.trans ?_ (input_ratio r t p hν (initialRead J b h g)))
  exact sum_congr rfl fun w _ => congrArg ((r.volume t p hν).experiment.mass w * ·)
    (initial_eq r t p hν h g w)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
