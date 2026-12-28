module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Transfer.Change.Average
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Trial.Magnetic.Continuous

/-! The predictive marginal obtained by averaging over the wall is the
old marginal in the actual state. Compare its cost with another state. -/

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

theorem history (X : ℝ) (w : History ν U J Z D A) (s : History ν U (J ∪ Z) P D A)
    (b : History ν U J P D A) (a : History μ U J P D A)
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
  have hc : Continuous k.uncurry := Magnetic.continuous_nextDensity ..
  have hp (z y) : 0 < k z y := (s.prior X _).pos y
  have hd : Disjoint Z P := (s.fixed.mono_right subset_union_right).symm
  have hm (y) : (w.prior X p).out k y = (b.prior X p).d y :=
    Magnetic.average_nextDensity ν X D A p w.next hd y
  exact le_trans (le_add_of_nonneg_right
    (divergence_nonneg (ρ := reference 2 P) (b.prior X p).pos (a.prior X p).pos))
    (decompose (w.prior X p) (b.prior X p) (a.prior X p) hc hp hm).ge

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Block.Transfer.Change
