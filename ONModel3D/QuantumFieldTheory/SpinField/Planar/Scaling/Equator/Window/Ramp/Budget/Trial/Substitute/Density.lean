module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Screen
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.Zero

/-! The exact outer wall screens the conditional angular density of
a smaller true record. Zero conditional information identifies the
full continuous version of the density on almost every wall. -/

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

open UniqueCFT.Entropy
open Magnetic (Entry Inside old fresh labels nextDensity prediction)

private theorem measurable_divergence (h : History ν U L Z D A)
    (h' : History ν U (L ∪ P) Z D A) (X : ℝ) :
    Measurable (fun p => divergence (reference 2 Z) (h'.prior X p).d (h.prior X p).d) := by
  let F := fun r : Sample × Pattern 2 Z =>
    delta ((h'.prior X r.1).d r.2) ((h.prior X r.1).d r.2)
  have hf : Measurable F := by
    have hu := h'.prior_measurable X
    have hv := h.prior_measurable X
    exact ((hu.mul (hu.log.sub hv.log)).sub hu).add hv
  exact hf.stronglyMeasurable.integral_prod_right'.measurable

private theorem divergence_on (h : History ν U L Z D A)
    (h' : History ν U (L ∪ P) Z D A) (X : ℝ) :
    On (L ∪ P) D A (fun p => divergence (reference 2 Z) (h'.prior X p).d (h.prior X p).d) := by
  intro p q hs hn hm
  exact congrArg₂ (divergence (reference 2 Z))
    (funext fun z => h'.prior_on X z p q hs hn hm)
    (funext fun z => h.prior_on X z p q (fun i hi => hs i (mem_union_left _ hi)) hn hm)

namespace Frame

variable (s : Frame ν U P L Z D A) (w : Screen U P Z A) {Q : Finset Site}

include s

/-- After the outer wall has been revealed, the conditional density
of the inner true angles is independent of the terminal. This holds
simultaneously in every output angle for almost every wall. -/
theorem same_density (X : ℝ) (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      nextDensity ν X U (L ∪ P ∪ Z) D A (fill Z (p,z)) Q =
        nextDensity ν X U (L ∪ Z) D A (fill Z (p,z)) Q := by
  have r : History ν U (L ∪ Z) Q D A :=
    ⟨s.before.window, s.before.enlarged,
      hq.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left),
      s.before.white, s.before.trial⟩
  have r' : History ν U (L ∪ Z ∪ P) Q D A :=
    ⟨s.before.window, union_subset s.before.enlarged s.target, hq,
      s.before.white, s.before.trial⟩
  let f := fun p => divergence (reference 2 Q) (r'.prior X p).d (r.prior X p).d
  obtain ⟨i,h⟩ := Magnetic.cmi_divergence s.before.window X s.target s.before.enlarged
    s.before.white s.before.trial hq
  rw [w.zero s.region X s.history s.target s.before.white (Magnetic.inside_truth.mpr hi)] at h
  have hn : 0 ≤ f := fun p => divergence_nonneg (r'.prior X p).pos (r.prior X p).pos
  have hz : ∀ᵐ p ∂Magnetic.law ν X A, f p = 0 :=
    (integral_eq_zero_iff_of_nonneg hn i).mp h.symm
  have he : L ∪ P ∪ Z = L ∪ Z ∪ P := by ac_rfl
  have ho : On (L ∪ P ∪ Z) D A f := he.symm ▸ divergence_on r r' X
  filter_upwards [s.after.fiber (measurable_divergence r r' X) ho hz] with p hp
  rw [he]
  filter_upwards [hp] with z hzero
  exact divergence_zero (Magnetic.nextDensity_continuous ..) (Magnetic.nextDensity_continuous ..)
    (fun _ => Magnetic.nextDensity_pos ..) (fun _ => Magnetic.nextDensity_pos ..) hzero

end Frame

namespace Setting

variable (s : Setting ν U J P W L Z D A) (w : Screen U P Z A) {Q : Finset Site}

include s

theorem same_density (X : ℝ) (hq : Q ⊆ U \ (L ∪ Z ∪ P)) (hi : Q ⊆ w.V) :
    ∀ᵐ p ∂Magnetic.law ν X A, ∀ᵐ z ∂reference 2 Z,
      nextDensity ν X U (L ∪ P ∪ Z) D A (fill Z (p,z)) Q =
        nextDensity ν X U (L ∪ Z) D A (fill Z (p,z)) Q :=
  s.frame.same_density w X hq hi

end Setting

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute
end
