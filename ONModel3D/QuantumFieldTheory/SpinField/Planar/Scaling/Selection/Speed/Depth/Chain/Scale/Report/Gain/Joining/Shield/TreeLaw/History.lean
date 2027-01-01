module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Initial.History

/-! Use the charged histories directly on the fixed word array.
There is no extra normalization by the price of an erased subset. -/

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

open Filter
open Physical.Window (region)
open scoped Topology

variable {ι : Type*} {l : Filter ι} {W : ι → Finset Site}
    {R : ∀ i, Experiment.Rows (region L (W i)) B}
    {P₀ : (↥L.leaf → Word B m) → ℝ} {K : ↥L.nodes → Word B m → Law B}

open Initial (Margin Truncation goal cap variation apply_history)
open Physical.Cut (Request)

variable {T : Type} {M : Layout T} {I : Finset T}
    {a n d : ℕ} {F c ε y t₀ : ℝ}
    {hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes} {q' : Law (↥A → B)}

def Histories (l : Filter ι) (P : (↥L.leaf → Word B m) → ℝ)
    (K : ↥L.nodes → Word B m → Law B)
    (p : PricesAt B m Z) (hz : ∀ z ∈ Z, (k+1,z) ∈ L.nodes) (D : Finset ↥Z)
    (A : Finset L.Index) (q q' : Law (↥A → B)) (χ C y r : ℝ) (d n : ℕ) :=
  ∀ f : (↥A → B) → ℝ, (∀ i, f i ∈ Set.Icc 0 1) →
    ∃ x z : ι → ℝ, Tendsto x l (𝓝
      (value P K (fun w => cost (retain p D) hz w * f (A.restrict w)) /
        value P K (cost p hz))) ∧ Tendsto z l (𝓝 (q'.mean f)) ∧
    ∀ᶠ i in l, ∃ (X : Type)
      (S : Truncation X (cap C r n * (q.mean f)^χ) r d n (x i) (z i)), S.cost y ≤ y*r

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem comparison [l.NeBot] {H : Word B m → Law B} (hp : ∀ x, 0 < P₀ x)
    (h : Margin d F C (goal c ε) y t₀)
    (hi : Request M a c ε I δ) (hn : (n:ℝ)+1 ≤ F*I.card)
    (he : Difference q' (law (fun _ => H) hp (fun _ => zero_lt_one) A) (Initial.variation C t₀ n) χ)
    (ht : Histories l P₀ K p hz D A (law (fun _ => H) hp (fun _ => zero_lt_one) A)
      q' χ C y t₀ d n) :
    Comparison H P₀ K hp p hz D A (δ/8) χ := by
  refine apply_history (l := l) h hi hn he ?_
  intro f hf
  rw [law_mean,div_mul_eq_mul_div,mul_div_cancel₀ _
    (value_pos K hp (cost_pos (retain p D) hz)).ne']
  exact ht f hf

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
