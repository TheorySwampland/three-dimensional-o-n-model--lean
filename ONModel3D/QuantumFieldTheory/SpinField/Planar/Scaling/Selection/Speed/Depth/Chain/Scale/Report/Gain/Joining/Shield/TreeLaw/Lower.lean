module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Below
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Comparison

/-! The lower comparison has an exterior product only in its
numerator. Its denominator is the full original product, evaluated
at the same field and the same conditional sensor. -/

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

open Critical
open Experiment.Reading (regroup)
open Physical.Window (region chosen)
open Recovery.Layer.Band.Tree (child)

variable (P₁ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (t : Balance.Track B ρ J b G) (K : Rules B m) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes)


def external (P₁ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (H : Word B m → Law B) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (D : Finset ↥Z)
    (A : Finset L.Index) (f : (↥A → B) → ℝ) :=
  (∫ ω, (∏ z ∈ Dᶜ, factor P₁ H p hz z ω) *
    (Law.array (signals P₁ L H A ω)).mean f ∂μ.toMeasure) /
    ∫ ω, ∏ z, factor P₁ H p hz z ω ∂μ.toMeasure

def Lower (P₁ : Reference.Sensor (Field 2) B) (μ : ProbabilityMeasure (Field 2))
    (H : Word B m → Law B) (p : PricesAt B m Z)
    (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (D : Finset ↥Z)
    (A : Finset L.Index) (δ χ : ℝ) :=
  ∀ f : (↥A → B) → ℝ, (∀ y, f y ∈ Set.Icc 0 1) →
    let z := ∫ ω, (Law.array (signals P₁ L H A ω)).mean f ∂μ.toMeasure
    |external P₁ μ H p hz D A f - z| ≤ δ * z^χ

include t in
theorem lower_compare (hl : L.Separate)
    (ha : A ⊆ earlier L k)
    (hd : (A : Set L.Index).Pairwise (fun i j => Disjoint (below L i) (below L j)))
    (ho : ∀ z ∉ D, ∀ x ∈ A, Disjoint ((shadows hz).sites z) (below L x))
    {κ : ℝ} (hq : Base μ.toMeasure (signals P₁ L ρ.kernel A)
      (law (L := L) (fun _ => ρ.kernel) (sensor_pos (regroup P₁ m) μ L.leaf)
        (fun _ => zero_lt_one) A) κ)
    (he : Lower P₁ μ ρ.kernel p hz D A δ χ) :
    Comparison ρ.kernel (entries ((regroup P₁ m).draw μ) L.leaf)
      (fun z => mixed ρ.kernel K k z.val) (sensor_pos (regroup P₁ m) μ L.leaf) p hz D A δ χ := by
  intro f hf
  rw [law_mean,div_mul_eq_mul_div,mul_div_cancel₀ _
    (value_pos _ (sensor_pos (regroup P₁ m) μ L.leaf) (cost_pos (retain p D) hz)).ne',
    lower (t := t) P₁ μ K p hz hl ha hd ho f,partition (t := t) P₁ μ K p hz hl,← hq.table]
  exact he f hf

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
