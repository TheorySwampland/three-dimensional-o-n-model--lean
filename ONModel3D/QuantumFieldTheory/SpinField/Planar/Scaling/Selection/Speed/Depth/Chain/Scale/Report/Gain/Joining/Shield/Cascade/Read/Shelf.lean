module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Read.Charged
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Cascade.Read.Variation

/-! Use the actual positive trial to read any bounded function on the settled coarse antichain. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw

open Finset Filter MeasureTheory StatisticalMechanics NonGaussian Reference Carrier
open UniqueCFT.Report (Law)
open Recovery.Letter (Word)
open Experiment (PricesAt)
open Experiment.Reading (regroup)
open Physical.Window (region)
open scoped Classical Topology

attribute [local instance 2000] indexDecidable stopDecidable
attribute [local instance] initialProbability priceProbability

variable {B U : Type} [Fintype B] [Fintype U] {m : ℕ}
    [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B]
    [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {ρ : Tier.Route B (Word B m)} {J : Word B m → Law U} {b : U → B}
    {G : Balance.Book (Word B m) U}
    {L R : Experiment.Layout m} {r : Experiment.Rows L B} {v : Experiment.Rows R B}
    {Z : Finset Site} {k : ℕ} {e : Experiment.Extends L R k}
    {ν : ProbabilityMeasure (SpinConfiguration 2)}
open Experiment (Pixels)

variable {T : Translation.Tilt (Word B m)} {τ δ D₀ : ℝ}
    (p : ℕ → Pixels B) (σ : SpinConfiguration 2) (h : T.Disk δ D₀)
    (ht : |τ| < δ) (s N : ℕ) (depth : ℕ → ℕ) (K : Rules B m)
    {P : Reference.Sensor (Field 2) B} {μ : FieldLaw 2}

local notation "L₀" => charts T s N
local notation "Λ" => areas p s depth T
local notation "w" => samples p σ h ht s N depth
local notation "v₀" => privateRows p σ h ht s N depth ρ.kernel K

variable {ε : ℝ}

set_option maxHeartbeats 1700000 in
theorem shelf (hν : IsFreeBoundaryState betaChi ν)
    (t : Balance.Track B ρ J b G) (hp : T.base = (regroup P m).draw μ)
    (h₀ : ∀ x, Tendsto (fun i => (w i).moment ν ρ.kernel (L₀).leaf x)
      atTop (𝓝 (entries T.base (L₀).leaf x)))
    (A : Finset (L₀).Index) (ha : ∀ x ∈ A, ∃ z, x = Sum.inr z) (hε : 0 < ε) :
    ∀ᶠ i in atTop, ∀ f : (↥A → B) → ℝ, (∀ y, f y ∈ Set.Icc (0:ℝ) 1) →
      |(∫ x, f (A.restrict (extract (L := region L₀ (Λ i)) b
        (((region L₀ (Λ i)).embedding (depth i)).project b x.2)))
        ∂((v₀ i).restart t (chartPrice h ht s N) (depth i) hν).weight.law) -
        markedValue μ (regroup P m) ρ.kernel K (chartPrice h ht s N)
          (f ∘ stops A ha)| ≤ ε := by
  refine all_tests (μ := fun i =>
    ((v₀ i).restart t (chartPrice h ht s N) (depth i) hν).weight.law)
    (Z := fun i x => A.restrict (extract (L := region L₀ (Λ i)) b
      (((region L₀ (Λ i)).embedding (depth i)).project b x.2)))
    ?_ (charged p σ h ht s N depth K hν t hp h₀ A ha) hε
  intro i
  exact (measurable_of_finite (fun y => A.restrict (extract (L := region L₀ (Λ i)) b
    (((region L₀ (Λ i)).embedding (depth i)).project b y)))).comp measurable_snd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Physical.TreeLaw
end
