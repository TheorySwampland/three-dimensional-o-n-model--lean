module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.TreeLaw.Coarse
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Window.Outside
import Mathlib.Tactic.Choose

/-! Upper stops transport to an antichain of priced or later cells.
All input prices are retained there. The reference uses the same
test at the original channel on the coarse tree. -/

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

open Physical.Window (place chosen)

variable {j : ℕ} {H : Word B m → Law B}
    {K : ↥(L.grow (j+1)).nodes → Word B m → Law B}
    {K₀ : ↥L.nodes → Word B m → Law B}
    {P₁ : (↥(L.grow (j+1)).leaf → Word B m) → ℝ}
    {P₀ : (↥L.leaf → Word B m) → ℝ}
    {S₁ : Finset (L.grow (j+1)).Index} {hZ : Z ⊆ L.leaf}

def Upper (H : Word B m → Law B) (P₀ : (↥L.leaf → Word B m) → ℝ)
    (K₀ : ↥L.nodes → Word B m → Law B) (p : PricesAt B m Z)
    (hZ : Z ⊆ L.leaf) (A : Finset L.Index) (δ χ : ℝ) :=
  ∀ f : (↥A → B) → ℝ, (∀ y, f y ∈ Set.Icc 0 1) →
    let z := value P₀ (fun _ => H) (fun y => f (A.restrict y)) /
      value (L := L) P₀ (fun _ => H) (fun _ => 1)
    |value P₀ K₀ (fun y => rawCost p hZ y * f (A.restrict y)) /
      value P₀ K₀ (rawCost p hZ) - z| ≤ δ * z^χ

omit [Fintype B] [Nonempty B] [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem cropped (hh : ∀ x ∈ S₁, j+2 ≤ (L.grow (j+1)).level x)
    {f : (↥S₁ → B) → ℝ} (hf : ∀ y, f y ∈ Set.Icc 0 1) :
    ∃ g : (↥(chosen (L.embedding j) S₁) → B) → ℝ, (∀ y, g y ∈ Set.Icc 0 1) ∧
      ∀ y, f (S₁.restrict y) = g ((chosen (L.embedding j) S₁).restrict (crop L j y)) := by
  choose z hz using fun i : ↥S₁ => represented hh i i.property
  have hm (i : ↥S₁) : (Sum.inr (z i) : L.Index) ∈ chosen (L.embedding j) S₁ :=
    mem_image.mpr ⟨z i,(Window.select_iff _ _ _).mpr (by rw [hz]; exact i.property),rfl⟩
  refine ⟨fun w => f (fun i => w ⟨_,hm i⟩),fun _ => hf _,fun y => congrArg f ?_⟩
  exact funext fun i => congrArg y (hz i).symm

omit [MeasurableSpace B] [MeasurableSingletonClass B] in
theorem upper (hp : ∀ x, 0 < P₁ x)
    (hm : Marginal L j H P₁ K P₀ K₀)
    (hh : ∀ x ∈ S₁, j+2 ≤ (L.grow (j+1)).level x)
    (hu : Upper H P₀ K₀ p hZ (chosen (L.embedding j) S₁) δ χ) :
    Comparison H P₁ K hp p (k := j) (fun z h => (L.priced j z).mpr (hZ h)) ∅ S₁ δ χ := by
  let hz := fun z h => (L.priced j z).mpr (hZ h)
  let A := chosen (L.embedding j) S₁
  intro f hf
  obtain ⟨g,hg,he⟩ := cropped hh hf
  have hm₁ := (hm (fun y => rawCost p hZ y * g (A.restrict y))).1
  have hm₂ := (hm (rawCost p hZ)).1
  have hm₃ := (hm (fun y => g (A.restrict y))).2
  have hm₄ := (hm (fun _ => 1)).2
  have hr : retain p ∅ = p := by cases p; simp [retain]
  rw [law_mean,law_mean,div_mul_eq_mul_div,mul_div_cancel₀ _
    (value_pos K hp (cost_pos (retain p ∅) hz)).ne',hr]
  have h := hu g hg
  dsimp only at h
  rw [← hm₁,← hm₂,← hm₃,← hm₄] at h
  simp only [one_mul,he]
  exact h

end TreeLaw

end Physical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
