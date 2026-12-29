module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Fit.Rectangle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Generate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Opening.Guard.Definition

/-! Each retained report box can be redrawn against the opposite box
and the true planar record at the cost of one magnetic approximation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label

open Critical Filter MeasureTheory Scaling QFTInfra.Foundation
open StatisticalMechanics NonGaussian
open Block (Contains)
open Block.Unit (Rectangular)
open Block.Distance (sample)
open Block.Compact (Joint)
open Block.Variation (project)
open Cell (information)
open Scaling.Equator.Arm.Opening.Guard (Flat)
open scoped Topology

local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {S : LatticeFamily} {z : Spacing → Spacing}
    {a : ℕ → Spacing} {μ : FieldLaw 2} {D E : Set (Point 2)} {T : ℕ → Finset Site}

theorem planar_box_price (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (ha : Vanishing a) (hlim : Tendsto (fun i => law ν S z (a i)) atTop (𝓝 μ))
    (hμ : μ.toMeasure ≠ Measure.dirac (0 : Field 2)) (hD : Rectangular D)
    {s : ℝ} (hs : 0 < s) (hGap : ∀ x ∈ D, ∀ y ∈ E ∪ {q : Point 2 | q 0 = 0}, s ≤ dist x y)
    (hFlat : ∀ᶠ n in atTop, Flat (T n)) :
    ∃ b : ℕ → Cut, Block.Generates D μ b ∧ ∃ K : ℕ → Ω × Ω → ℝ,
      (∀ᶠ n in atTop, Joint ν.toMeasure (information (location (a n) ⁻¹' D))
        (information ((location (a n) ⁻¹' E) ∪ ↑(T n))) (K n)) ∧
      ∀ ε > 0, ∀ᶠ j in atTop, ∀ᶠ n in atTop,
        Measurable[information (location (a n) ⁻¹' D)] (sample S z a b j n) ∧
        (∫ q, |K n q - project ν.toMeasure (sample S z a b j n) (K n) q|
          ∂ν.toMeasure.prod ν.toMeasure) < ε := by
  obtain ⟨b,hb⟩ := Block.generates D μ
  let Y (n : ℕ) := (location (a n) ⁻¹' E) ∪ (T n : Set Site)
  have hGap' : ∀ᶠ n in atTop, ∀ x ∈ location (a n) ⁻¹' D, ∀ y ∈ Y n,
      s ≤ (a n).val * ‖x-y‖ := by
    filter_upwards [hFlat] with n hn x hx y hy
    rw [← Block.Unit.distance]
    apply hGap _ hx _
    rcases hy with hy | hy
    · exact Or.inl hy
    · exact Or.inr (by simp [location,hn _ hy])
  obtain ⟨hOne,hG⟩ := Block.Distance.rectangle hν hS ha hlim hμ hD hb hs hGap'
  obtain ⟨_,_,K,hK⟩ := hG.densities hν
  have hk := hK.mono fun _ h => h.1
  refine ⟨b,hb,K,hk,?_⟩
  have hContains : Contains D a (fun n => location (a n) ⁻¹' D) :=
    fun _ hf => .of_forall fun _ => Set.preimage_mono hf.2
  intro ε hε
  filter_upwards [Block.Distance.estimate hν hS hG hk hOne ε hε,
    Block.Distance.local_record hS z hb hContains] with j hTest hMeas
  exact hMeas.and hTest

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Relay.Label
end
