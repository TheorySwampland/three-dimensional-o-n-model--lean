module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Factor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Mass

/-! Use the original denominator for every stopped test, including
when some local prices in its numerator have been removed. The
test is arbitrary on the finite alphabet. -/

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

open Growth.Private (Volume)

variable {Ω : Type} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    {Λ : Finset Site}

omit [Fintype Ω] [MeasurableSingletonClass Ω] in
private theorem scale (w : Raw.Weight Λ Ω) [IsProbabilityMeasure w.law]
    {l u : ℝ} (p q : Raw.Tilt (Pattern 2 Λ × Ω) l u) (f : Ω → ℝ) :
    ratio w p q * (∫ x, f x.2 ∂(p.weight w).law) =
      (∫ x, p.factor x * f x.2 ∂w.law) / ∫ x, q.factor x ∂w.law := by
  rw [ratio,p.law,integral_tilted]
  simp only [Real.exp_log (p.positive _),smul_eq_mul,div_mul_eq_mul_div,integral_div]
  rw [mul_div_cancel₀ _ (p.mean_pos w).ne']

def normalizer (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : Experiment.Rows L B)
    (H : Word B m → Law B) (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :=
  ∫ σ, ∏ z, activity H r p (read L.region σ) hz z ∂ν.toMeasure

theorem denominator (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    (∫ x, (p.tilt L b k).factor x ∂(r.restart t p k hν).base.law) =
      normalizer ν r ρ.kernel p hz := by
  let a := r.restart t p k hν
  let d (w : a.State) := p.value (L.word b k w)
  refine ((Raw.display a.base).law d).trans ((Precision.bare_mean a d).trans ?_)
  exact integral_congr_ae (.of_forall fun σ => bare_price hl t r p _ hz)

theorem weighted_mean (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (A : Finset L.Index) (D : Finset ↥Z)
    (f : (↥A → B) → ℝ) :
    ratio (r.restart t p k hν).base ((retain p D).tilt L b k) (p.tilt L b k) *
      (law t A (r.restart t (retain p D) k hν).weight).mean f =
      (∫ σ, ((r.book t).law (read L.region σ)).mean (marked (retain p D) b k A f)
        ∂ν.toMeasure) / normalizer ν r ρ.kernel p hz := by
  let a := r.restart t p k hν
  let g := marked (retain p D) b k A f
  have he := scale a.base ((retain p D).tilt L b k) (p.tilt L b k) (f ∘ stopped A b)
  refine (congrArg (_ * ·) (law_mean t A (r.restart t (retain p D) k hν).weight f).symm).trans
    (he.trans ?_)
  exact congrArg₂ (· / ·) (((Raw.display a.base).law g).trans (Precision.bare_mean a g))
    (denominator hν hl t r p hz)

end Cut

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
