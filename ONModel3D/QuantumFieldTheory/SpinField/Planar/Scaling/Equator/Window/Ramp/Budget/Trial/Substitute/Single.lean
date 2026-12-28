module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Row

/-! One actual magnetic substitution in the entropy table containing
the exact old pins, Gaussian records and earlier magnetic trials. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute

open MeasureTheory StatisticalMechanics Finset
open NonGaussian (betaChi)
open Critical
open Stress.Fixed.Construction.Displacement.Report
open Magnetic (Sample Tag On fill)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {ν : Channel.State} {J W P Z U L : Finset Site} {D : Finset White.Tag}
    {A : Finset Tag} {X : ℝ}

open Magnetic (Entry Inside old labels)
open UniqueCFT.Entropy
open scoped Real

variable {Q : Finset Site} {j : Tag} {E : Set Sample} {a C : ℝ}

namespace Frame

variable (s : Frame ν U P L Z D A) (w : Screen U P Z A)

include s

/-- Replace the fresh true window by the actual two-sign trial or
the true parent wall. The coefficients can be chosen before sampling
the answers. The exceptional term uses only the unconditional probability
of rejection and the initial field budget. -/
theorem compare (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p)
    {d : ℝ} (hcost : Integrable (s.overhead E X) (Magnetic.law ν X A) ∧
      (∫ p, s.overhead E X p ∂Magnetic.law ν X A) ≤ d) :
    Comparison (Magnetic.H ν X) (Magnetic.old (truth P)) (labels (White.labels L D) A)
      (Magnetic.old (truth Q)) (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      d := by
  have hq' : Q ⊆ U \ (L ∪ P) :=
    hq.trans (sdiff_subset_sdiff (Subset.refl _) (union_subset_union subset_union_left (Subset.refl _)))
  obtain ⟨if₀, h₀⟩ := Magnetic.cmi_divergence s.before.window X s.target s.history
    s.before.white s.before.trial hq'
  obtain ⟨if₁,h₁⟩ := Magnetic.cmi_bitCost s.before.window X s.target s.history
    s.before.white s.before.trial (hj.trans w.cover) hn
  obtain ⟨if₂,h₂⟩ := Magnetic.cmi_divergence s.before.window X s.target s.history
    s.before.white s.before.trial s.after.next
  obtain ⟨if₃, h₃⟩ := hcost
  have i₁ : Integrable (fun p => (1 - a) * trialFee ν X U L P D A j p)
      (Magnetic.law ν X A) := if₁.const_mul _
  have i₂ : Integrable (fun p => a * angleFee ν X U L P Z D A p) (Magnetic.law ν X A) :=
    if₂.const_mul _
  have i₁₂ : Integrable (fun p => (1 - a) * trialFee ν X U L P D A j p +
      a * angleFee ν X U L P Z D A p) (Magnetic.law ν X A) := i₁.add i₂
  have hu := integral_mono_ae if₀ (i₁₂.add if₃) (s.row w e ha hb hq hi hj hn hg)
  simp only [Pi.add_apply] at hu
  rw [integral_add i₁₂ if₃, integral_add i₁ i₂,
    integral_const_mul (1 - a), integral_const_mul a] at hu
  rw [Comparison,h₀,h₁,h₂]
  exact hu.trans (add_le_add_right h₃ _)

end Frame

namespace Setting

variable (s : Setting ν U J P W L Z D A) (w : Screen U P Z A)

include s

theorem compare (e : Exclusion L Z D A E) (ha : 0 ≤ a) (hb : a ≤ 1)
    (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) (hj : j.2.1 ⊆ w.V) (hn : j ∉ A)
    (hg : ∀ᵐ p ∂Magnetic.law ν X A, Compares ν X U L Z Q D A j E a p)
    (hc : 0 ≤ C) (h : ∀ B : Set Channel.Field,
      (∫ σ in B, max (increment ν J P W σ) 0 ∂ν.toMeasure) ≤ C * √(ν.toMeasure.real B))
    (he : (Magnetic.law ν X A).real E ≤ 1/25) :
    Comparison (Magnetic.H ν X) (Magnetic.old (truth P)) (labels (White.labels L D) A)
      (Magnetic.old (truth Q)) (Magnetic.fresh {j}) (Magnetic.old (truth Z)) a
      ((C + 3) * √((Magnetic.law ν X A).real E)) :=
  s.frame.compare w e ha hb hq hi hj hn hg (s.charge_small e X hc h he)

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
