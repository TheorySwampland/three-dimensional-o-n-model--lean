module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Kernel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Integral

/-! All dependence on the angular measure is in a single joint
moment of the initial words. The remaining coefficient is a finite
product of the actual projected rows. -/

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

namespace TreeLaw

variable {η : Pattern 2 L.region}

def root (y : L.Index → B) (z : ↥L.leaf) : Word B m :=
  fun d => y (.inl (z,d))

def start (r : Experiment.Rows L B) (η : Pattern 2 L.region) :=
  Law.array (fun z => Law.array (fun d => r.sensor z d η))

def moment (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : Experiment.Rows L B) (u : ↥L.leaf → Word B m) :=
  ∫ σ, (start r (read L.region σ)).mass u ∂ν.toMeasure

def term (K : ↥L.nodes → Word B m → Law B) (y : L.Index → B) :=
  ∏ z : ↥L.nodes, (K z (data y z)).mass (y (.inr z))

def value (P : (↥L.leaf → Word B m) → ℝ)
    (K : ↥L.nodes → Word B m → Law B) (f : (L.Index → B) → ℝ) :=
  ∑ y, P (root y) * term K y * f y

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem prices (r : Experiment.Rows L B) (H : Word B m → Law B)
    (η : Pattern 2 L.region) (y : L.Index → B) :
    (∏ i, (reduced H r η y i).mass (y i)) =
      (start r η).mass (root y) * term (channel H r) y := by
  rw [Fintype.prod_sum_type,Fintype.prod_prod_type]
  rfl

omit [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem integrable (ν : ProbabilityMeasure (SpinConfiguration 2))
    (r : Experiment.Rows L B) (u : ↥L.leaf → Word B m) :
    Integrable (fun σ => (start r (read L.region σ)).mass u) ν.toMeasure := by
  refine (integrable_const (μ := ν.toMeasure) (1:ℝ)).mono' ?_ (.of_forall fun σ => ?_)
  · refine Measurable.aestronglyMeasurable ?_
    exact Finset.measurable_fun_prod univ fun z _ =>
      Finset.measurable_fun_prod univ fun d _ =>
        ((r.measurable z d (u z d)).comp (LayerBridge.Exterior.continuous_read _).measurable)
  rw [Real.norm_of_nonneg (Law.positive ..).le]
  exact Law.le_one _ _

theorem draw (ν : ProbabilityMeasure (SpinConfiguration 2))
    (t : Balance.Track B ρ J b G) (r : Experiment.Rows L B)
    (f : (L.Index → B) → ℝ) :
    Window.draw ν t r (f ∘ extract b) =
      value (moment ν r) (channel ρ.kernel r) f := by
  unfold Window.draw value
  simp_rw [project,prices]
  rw [integral_finsetSum _ fun y _ =>
    ((integrable ν r (root y)).mul_const _).mul_const _]
  exact sum_congr rfl fun y _ => by
    rw [integral_mul_const,integral_mul_const]
    rfl

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
