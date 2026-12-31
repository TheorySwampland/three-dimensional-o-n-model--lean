module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Physical.Pixel

/-! At fixed spins the stopped letters have the product of the
placement-dependent output laws. This applies also when the chosen
cut has both sensor pixels and ordinary parent outputs. -/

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

def signal (r : Experiment.Rows L B) (H : Word B m → Law B) (η : Pattern 2 L.region) :
    L.Index → Law B
  | .inl (z,d) => r.sensor z d η
  | .inr i => r.output H η i.val.1 i.val.2

theorem signal_mean (hl : L.Separate) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (η : Pattern 2 L.region) (x : L.Index) (f : B → ℝ) :
    ((r.book t).law η).mean (fun w => f (extract b w x)) =
      (signal r ρ.kernel η x).mean f := by
  cases x with
  | inl a =>
    have h := sensor_mean t r η (θ := fun _ : Unit => a)
      (fun _ _ _ => Subsingleton.elim _ _) (fun w => f (w ()))
    refine h.trans ?_
    have hu := Law.array_factor (fun _ : Unit => r.sensor a.1 a.2 η) (fun _ => f)
    rcases a with ⟨z,d⟩
    simpa only [Fintype.prod_unique,signal] using hu
  | inr i =>
    rcases i with ⟨⟨j,x⟩,hx⟩
    have h := r.independent t η hl (z := fun _ : Unit => x)
      (fun _ _ _ => Subsingleton.elim _ _) (i := j) (fun _ => hx) (fun _ => f)
    simpa only [Fintype.prod_unique,signal,extract,L.atom_eq _ hx] using h

theorem independent (hl : L.Separate) (t : Balance.Track B ρ J b G)
    (r : Experiment.Rows L B) (η : Pattern 2 L.region)
    (hd : (A : Set L.Index).Pairwise (fun i j => Disjoint (below L i) (below L j))) :
    Experiment.Independent ((r.book t).law η) (stopped A b)
      (fun i => signal r ρ.kernel η i.val) := by
  intro g
  refine (Ordered.mean_product (K := r.book t) η univ (fun i : ↥A => below L i.val)
    (fun i w => g i (extract b w i.val)) (fun i _ => (below_closed L i.val).book)
    (fun _ _ _ _ he => congrArg _ (common (he _ (below_self ..))))
    (fun i _ j _ he => hd i.property j.property (fun h => he (Subtype.ext h)))).trans ?_
  exact prod_congr rfl fun _ _ => signal_mean hl t r η _ _

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
