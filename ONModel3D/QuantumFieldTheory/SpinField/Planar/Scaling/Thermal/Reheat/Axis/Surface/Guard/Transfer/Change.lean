module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Substitute.History
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Detect.Average.Magnetic.Cost
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Change.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Density

/-! Averaging a conditional predictor over the full boundary gives
the prediction before the boundary is known. The entropy chain rule
compares its error with a predictor obtained from another volume. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer

open Critical Filter MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Length (Band)
open scoped Topology

open Finset NonGaussian
open Equator.Window
open Equator.Window.Ramp Equator.Window.Ramp.Budget.Trial
open Equator.Window.Ramp.Budget.Trial.Relay.Collar (Dominates)
open UniqueCFT.Entropy
open LayerBridge.Surface (InRegion)
open LayerBridge.Exterior (read)
open scoped ENNReal

variable {β : ℝ} {ν μ : Channel.State} {U V J W P Z : Finset Site} {M : ℝ}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

namespace Change

open Substitute (Prior delta divergence divergence_nonneg)
open Magnetic (Sample On fill old labels)
open Detect.Window.Ramp.Budget.Trial.Substitute (History)
open Detect.Window.Ramp.Budget.Trial.Magnetic (nextDensity)
open Recovery.Block.Transfer.Change (decompose)

theorem average (X : ℝ) (w : History β ν U J Z D A) (s : History β ν U (J ∪ Z) P D A)
    (a : History β μ U J P D A)
    (hi : Integrable (fun p => divergence (reference 2 P)
      (s.prior X p).d (a.prior X p).d) (Magnetic.law ν X A)) :
    let g := fun p => ∫ z, divergence (reference 2 P)
      (s.prior X (fill Z (p,z))).d (a.prior X p).d * (w.prior X p).d z ∂reference 2 Z
    Integrable g (Magnetic.law ν X A) ∧
      (∫ p, g p ∂Magnetic.law ν X A) =
        ∫ p, divergence (reference 2 P) (s.prior X p).d (a.prior X p).d ∂Magnetic.law ν X A := by
  let f := fun p => divergence (reference 2 P) (s.prior X p).d (a.prior X p).d
  have hm : Measurable f := by
    have hu := s.prior_measurable X
    have hv := a.prior_measurable X
    exact (((hu.mul (hu.log.sub hv.log)).sub hu).add hv).stronglyMeasurable.integral_prod_right'.measurable
  have ho : On (J ∪ Z) D A f := by
    intro p q hs hn ht
    exact congrArg₂ (divergence (reference 2 P))
      (funext fun y => s.prior_on X y p q hs hn ht)
      (funext fun y => a.prior_on X y p q (fun i iJ => hs i (mem_union_left _ iJ)) hn ht)
  have he (p : Sample) (z : Pattern 2 Z) : (a.prior X (fill Z (p,z))).d = (a.prior X p).d :=
    funext fun y => a.prior_on X y _ _ (fun i iJ => by
      simp [fill,White.fill,fillRegion,disjoint_left.mp w.fixed.symm iJ]) (fun _ _ => rfl)
      (fun _ _ => rfl)
  have h := w.average X hm ho hi
  simp only [f,he] at h
  exact h

theorem history (X : ℝ) (w : History β ν U J Z D A) (s : History β ν U (J ∪ Z) P D A)
    (b : History β ν U J P D A) (a : History β μ U J P D A)
    (hi : Integrable (fun p => divergence (reference 2 P)
      (s.prior X p).d (b.prior X p).d) (Magnetic.law ν X A))
    (hj : Integrable (fun p => divergence (reference 2 P)
      (s.prior X p).d (a.prior X p).d) (Magnetic.law ν X A)) :
    (∫ p, divergence (reference 2 P) (s.prior X p).d (b.prior X p).d ∂Magnetic.law ν X A) ≤
      ∫ p, divergence (reference 2 P) (s.prior X p).d (a.prior X p).d ∂Magnetic.law ν X A := by
  obtain ⟨h₁,e₁⟩ := average X w s b hi
  obtain ⟨h₂,e₂⟩ := average X w s a hj
  rw [← e₁,← e₂]
  refine integral_mono h₁ h₂ fun p => ?_
  let k (z : Pattern 2 Z) := (s.prior X (fill Z (p,z))).d
  have hc : Continuous k.uncurry := Detect.Window.Ramp.Budget.Trial.Magnetic.continuous_nextDensity (β := β) ..
  have hp (z y) : 0 < k z y := (s.prior X _).pos y
  have hd : Disjoint Z P := (s.fixed.mono_right subset_union_right).symm
  have hm (y) : (w.prior X p).out k y = (b.prior X p).d y :=
    Detect.Window.Ramp.Budget.Trial.Magnetic.average_nextDensity (β := β) ν X D A p w.next hd y
  exact le_trans (le_add_of_nonneg_right
    (divergence_nonneg (ρ := reference 2 P) (b.prior X p).pos (a.prior X p).pos))
    (decompose (w.prior X p) (b.prior X p) (a.prior X p) hc hp hm).ge

theorem bound (X : ℝ) (hν : ResamplesWindow β U ν)
    (hμ : ResamplesWindow β U μ) (hj : J ⊆ U) (hw : W ⊆ U)
    (hp : P ⊆ U \ (J ∪ W)) (hd : ∀ i ∈ D, i.1 ∈ U) (ha : ∀ k ∈ A, k.2.1 ⊆ U)
    (hi : Integrable (fun p => divergence (reference 2 P)
      (nextDensity β ν X U (J ∪ W) D A p P) (nextDensity β μ X U J D A p P))
      (Magnetic.law ν X A)) :
    cmi (Magnetic.H ν X) (old (truth W)) (labels (White.labels J D) A) (old (truth P)) ≤
      ∫ p, divergence (reference 2 P)
        (nextDensity β ν X U (J ∪ W) D A p P) (nextDensity β μ X U J D A p P)
        ∂Magnetic.law ν X A := by
  obtain ⟨ht,he⟩ := Detect.Window.Ramp.Budget.Trial.Magnetic.cmi_divergence hν X hw hj hd ha hp
  rw [he]
  have hz : W \ J ⊆ U \ J := sdiff_subset_sdiff hw (Subset.refl _)
  have hp' : P ⊆ U \ J := hp.trans (sdiff_subset_sdiff (Subset.refl _) subset_union_left)
  have h : J ∪ (W \ J) = J ∪ W := union_sdiff_self_eq_union
  rw [← h] at hp ht hi ⊢
  have w : History β ν U J (W \ J) D A := ⟨hν,hj,hz,hd,ha⟩
  exact history X w ⟨hν,w.enlarged,hp,hd,ha⟩ ⟨hν,hj,hp',hd,ha⟩ ⟨hμ,hj,hp',hd,ha⟩ ht hi

end Change

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface.Guard.Transfer
end
