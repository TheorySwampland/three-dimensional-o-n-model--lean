module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Change.Center
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Substitute.History

/-! A fresh wall can be integrated first. The density chosen at the old
record stays fixed, even if it was computed in a different volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer.Change

open MeasureTheory Finset StatisticalMechanics
open Critical NonGaussian
open Stress.Fixed.Construction.Displacement.Report
open Scaling.Equator.Window
open Ramp Ramp.Budget.Trial
open Substitute (History Prior delta divergence divergence_nonneg)
open Magnetic (Sample On fill nextDensity)

variable {ν μ : Channel.State} {U J Z P W : Finset Site}
    {D : Finset White.Tag} {A : Finset Magnetic.Tag}

theorem average (X : ℝ) (w : History ν U J Z D A) (s : History ν U (J ∪ Z) P D A)
    (a : History μ U J P D A)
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

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer.Change
