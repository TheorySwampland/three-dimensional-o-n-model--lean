module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Price
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Stop

/-! The entire numerator factors at fixed spins. This only uses
disjoint earlier dependencies and the conditional private table,
not any independence assertion for the unconditioned letters. -/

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

def marked (p : PricesAt B m Z) (b : U → B) (k : ℕ)
    (A : Finset L.Index) (f : (↥A → B) → ℝ) (x : L.State B U) :=
  p.value (L.word b k x) * f (stopped A b x)

def testLaw (H : Word B m → Law B) (r : Experiment.Rows L B)
    (η : Pattern 2 L.region) (A : Finset L.Index) :=
  Law.array (fun i : ↥A => signal r H η i.val)

theorem factor (hl : L.Separate) (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (p : PricesAt B m Z) (η : Pattern 2 L.region)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (F : Slice L I)
    (f : (↥F.bottom → B) → ℝ) :
    ((r.book t).law η).mean (marked (retain p (F.removed (shadows hz))) b k F.bottom f) =
      (∏ z ∈ (F.removed (shadows hz))ᶜ, activity ρ.kernel r p η hz z) *
        (testLaw ρ.kernel r η F.bottom).mean f := by
  let G := shadows hz
  let D := F.removed G
  let u (x : L.State B U) := (retain p D).value (L.word b k x)
  let v (x : L.State B U) := f (stopped F.bottom b x)
  have hu : Ordered.Uses (F.kept G) u :=
    retained_uses (p := p) (b := b) (fun _ h => F.kept_covers G h) η
  have hv : Ordered.Uses F.before v :=
    fun _ _ he => congrArg f (funext fun i => common (he _ (F.included i.property)))
  exact (Ordered.mean_mul (K := r.book t) η (F.kept_closed G).book F.prior.book
    (F.disjoint_prices G).symm hu hv).trans (congrArg₂ (· * ·) (price hl t r p D η hz)
      ((independent hl t r η (F.disjoint_bottom hl)).image.mean f))

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
