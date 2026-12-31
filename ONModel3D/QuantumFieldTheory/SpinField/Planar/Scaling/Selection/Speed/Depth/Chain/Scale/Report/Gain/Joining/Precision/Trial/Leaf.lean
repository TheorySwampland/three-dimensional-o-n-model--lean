module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Array

/-! The physical numerator evaluated on the original spins, as a
single sum over private parent letters. The first factor at each
leaf includes the entire input word and the actual tilt. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision

open Finset MeasureTheory StatisticalMechanics NonGaussian
open LayerBridge.Exterior (read)
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Joining.Experiment (Layout Rows Prices)
open scoped Classical

variable {B U : Type} [Fintype B] [Fintype U] {m N : ℕ} {L : Layout m}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
    (r : Rows L B) (p : Prices L B) (J : Word B m → Law U) (b : U → B)

def sensor (σ : SpinConfiguration 2) (i : ↥L.leaf) :=
  Law.array fun d => r.sensor i d (read L.region σ)

def tiltedRow (σ : SpinConfiguration 2) :=
  marked (sensor r σ) p.factor (fun _ => J)

def cut (h : box N ⊆ L.leaf) : ↥(box N) ↪ ↥L.leaf :=
  ⟨fun z => ⟨z.val,h z.property⟩,fun _ _ he => Subtype.ext (congrArg (fun i : ↥L.leaf => i.val) he)⟩

theorem tilted_sum (σ : SpinConfiguration 2) (i : ↥L.leaf) :
    ∑ z, tiltedRow r p J σ i z = (sensor r σ i).mean (p.factor i) :=
  marked_sum _ _ _ _

theorem leaf_integral (ν : ProbabilityMeasure (SpinConfiguration 2))
    (h : box N ⊆ L.leaf) (g : Word B N → ℝ) :
    measureLeaf ν r (fun y => priceLeaf p y * initialRead J b h g y) =
      ∫ σ, ∑ z : ↥L.leaf → U, (∏ i, tiltedRow r p J σ i (z i)) * g (b ∘ (z ∘ cut h)) ∂ν.toMeasure := by
  refine integral_congr_ae (.of_forall fun σ => ?_)
  have he := weighted_array (sensor r σ) p.factor (fun _ => J)
    (fun z => g (b ∘ (z ∘ cut h)))
  refine Eq.trans ?_ he
  refine congrArg ((Law.array (sensor r σ)).mean) (funext fun y => ?_)
  have hx := (restrict_array (fun i => J (y i)) (cut h)).mean (fun w => g (b ∘ w))
  exact congrArg (priceLeaf p y * ·) hx.symm

theorem leaf_denominator (ν : ProbabilityMeasure (SpinConfiguration 2)) :
    measureLeaf ν r (priceLeaf p) =
      ∫ σ, ∏ i, (sensor r σ i).mean (p.factor i) ∂ν.toMeasure :=
  integral_congr_ae (.of_forall fun σ => Law.array_factor (sensor r σ) p.factor)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision
end
