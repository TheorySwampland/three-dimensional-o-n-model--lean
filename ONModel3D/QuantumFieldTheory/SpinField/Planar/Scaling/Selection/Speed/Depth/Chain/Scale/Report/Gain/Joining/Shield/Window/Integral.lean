module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cut.Ratio
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Projection

/-! Compare tests on fixed sets of upper nodes after discarding
every private coordinate below them. A retained numerator and its
full normalizing integral descend through the same projection. -/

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

namespace Window

variable {R : Experiment.Layout m} {j n : ℕ}
    {v v' : Experiment.Rows R B} {h : Experiment.Extends L R n}
    {a : Finset ↥L.nodes}

def draw (ν : ProbabilityMeasure (SpinConfiguration 2))
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (f : L.State B U → ℝ) :=
  ∫ σ, ((r.book t).law (read L.region σ)).mean f ∂ν.toMeasure

theorem original (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (p : PricesAt B m Z) (k : ℕ) (f : L.State B U → ℝ) :
    (∫ x, f x.2 ∂(r.restart t p k hν).base.law) = draw ν t r f :=
  ((Raw.display (r.restart t p k hν).base).law f).trans
    (Precision.bare_mean (r.restart t p k hν) f)

def price (p : PricesAt B m Z) (b : U → B) (k : ℕ) (w : L.State B U) :=
  p.value (L.word b k w)

theorem denominator (hν : IsFreeBoundaryState betaChi ν) (hl : L.Separate)
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) :
    Cut.normalizer ν r ρ.kernel p hz = draw ν t r (price p b k) :=
  (Cut.denominator hν hl t r p hz).symm.trans (original hν t r p k (price p b k))

structure Projects
    (ρ : Tier.Route B (Word B m)) (h : Experiment.Extends L R n)
    (r : Experiment.Rows L B) (v : Experiment.Rows R B) : Prop where
  laws : Experiment.Copies h r v ρ.kernel
  agrees : ∀ σ, Experiment.Extends.Agrees L n ρ.kernel r v
    (read L.region σ) (read R.region σ)

theorem Projects.draw_eq (a : Projects ρ h r v) (hl : R.Separate)
    (t : Balance.Track B ρ J b G) (f : R.State B U → ℝ) (g : L.State B U → ℝ)
    (he : ∀ w, f w = g (h.project b w)) :
    draw ν t v f = draw ν t r g := by
  rw [show f = g ∘ h.project b from funext he]
  exact integral_congr_ae (.of_forall fun σ => h.mean t hl (a.agrees σ) a.laws g)

omit [Fintype B] [Fintype U] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [MeasurableSpace U] [MeasurableSingletonClass U] in
theorem cost_eq (h : Experiment.Extends L R n) (hz : ∀ z ∈ Z, (j+1,z) ∈ L.nodes)
    (p : PricesAt B m Z) (b : U → B) (w : R.State B U) :
    price p b (n+1+j) w = price p b j (h.project b w) := by
  unfold price PricesAt.value
  exact prod_congr rfl fun z _ => congrArg (p.factor z) (h.word w (hz z z.property)).symm

end Window

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
