module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Array
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Branch

/-! At each node the daughter vector has the product law of the
actual microscopic sensors or of the preceding layer outputs.
The level and site may be chosen separately for every test. -/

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

open Balance (Image attach attach_mean)
open Layer.Sensor (parent)
open LayerBridge.Exterior (read)

attribute [local instance 2000] indexDecidable

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {z : ↥L.nodes}
    {η : Pattern 2 L.region}

def daughterLaw (H : Word B m → Law B) (r : Experiment.Rows L B) (η : Pattern 2 L.region) :
    ↥L.nodes → Law (Word B m)
  | ⟨(0,x),_⟩ => r.start H η x
  | ⟨(i+1,x),_⟩ => Law.array fun d => r.output H η i (L.down i x d)

theorem feed_mean (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (hl : L.Separate) (η : Pattern 2 L.region) (z : ↥L.nodes)
    (f : Word B m → ℝ) :
    ((r.book t).law η).mean (fun x => f (feed b x z)) =
      (daughterLaw ρ.kernel r η z).mean f := by
  rcases z with ⟨⟨_|i,y⟩,hy⟩
  · have h := r.independent_input t η (z := fun _ : Unit => y)
      (fun _ _ _ => Subsingleton.elim _ _) (fun _ => (L.base y).mp hy) (fun _ => f)
    simp only [Fintype.prod_unique] at h
    simp only [feed_zero,daughterLaw]
    exact h
  let v := L.down i y
  have hv : Function.Injective v := fun d e he => (hl i y y hy hy d e he).2
  have hh := r.independent t η hl hv (fun d => L.closed i y hy d)
  simp only [feed_succ,daughterLaw]
  exact hh.image.mean f

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
