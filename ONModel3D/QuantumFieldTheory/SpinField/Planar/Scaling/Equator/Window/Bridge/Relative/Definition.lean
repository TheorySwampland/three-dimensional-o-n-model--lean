module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Finite
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Comparison
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Screen

/-! Restoring a panel in the presence of a private magnetic history.
Only the extra information in an actual surrounding wall is charged
to the target. The original and augmented Gaussian panels may have
different weights at different sites. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi boxSum)
open Ramp Ramp.Budget.Trial
open Magnetic (old labels)
open UniqueCFT.Entropy (cmi)

def Bound (ν : Ramp.Channel.State) (ε : ℝ) (k : ℕ) (F : ℝ) : Prop :=
  ∀ {R : ℕ} {Λ U P J : Finset Site} {D : Finset White.Tag} {A : Finset Magnetic.Tag}
    {X Z N J₀ : ℝ} (σ : SpinConfiguration 2) (Y : Panel),
    let μ := volumeLaw betaChi Λ 0 σ
    LayerBridge.Surface.InRegion betaChi U μ → U ⊆ Λ → J ⊆ U → P ⊆ U →
    (∀ j ∈ D, j.1 ∈ U) → (∀ j ∈ A, j.2.1 ⊆ U) →
    0 < X → 0 ≤ Z → 1 ≤ N → 0 ≤ J₀ → Z/X ≤ 1 / boxSum ν R →
    Y.Fits U Z → Limited D Z → (∀ j ∈ D, j.1 ∉ Y.support) →
    (∀ x ∈ Y.support, move x (box (R+1)) ⊆ U) →
    (∀ x ∈ Y.support, Disjoint (P ∪ J) (move x (box (R+1)))) →
    (∀ x ∈ Y.support, ∀ j ∈ A, Disjoint j.2.1 (move x (box R))) →
    (∀ v ∈ Set.Icc (0:ℝ) 1, ∀ x ∈ Y.support,
      cmi (Magnetic.localH μ X U) (old (truth P))
        (labels (White.labels J (D ∪ (Panel.mk Y.support (fun z => v * Y.weight z)).read.toRight)) A)
        (old (truth (move x (box (R+1)) \ move x (box R)))) ≤ J₀) →
    cmi (Magnetic.localH μ X U) (old (truth P)) (labels (White.labels J D) A) (old Y.read) ≤
      (Y.support.card * (Z/X) * (F * (boxSum ν R / ((R:ℝ)+1)^3))) * (N^ε * J₀ + 1/N^k)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Relative
