module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.Infinity.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Motion.Label

/-! Pair an arbitrary bounded lattice cluster with an internally
invariant distant probe. The axial sign projection is centered before
the strict scalar prediction gain is applied. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux

open Filter MeasureTheory QFTInfra.Foundation
open StatisticalMechanics PhaseDiagram
open NonGaussian (betaChi)
open NonGaussian.Threshold (free_at_chi)
open Stress.Fixed (IsBoundedObservable IsCylinderProbe IsScalarProbe Observable
  prediction internalAverage internalAverage_dependsOn dependsOn_box_mono)
open Stress.Fixed.Gap (pairing)
open Stress.Fixed.Gap.Infinity
open QFTInfra.LatticeMaximalCorrelation (shift)
open scoped Classical Topology ContDiff

variable {r L n k : ℕ} {X Y : Observable} {v : Site} {A C R M q : ℝ}

abbrev law := XY.freeState betaChi

def Bound (q C : ℝ) (k n : ℕ) :=
  ∀ r ≥ n, ∀ L : ℕ, 2 ≤ L → k*r ≤ L → ∀ v : Site, 10*((L:ℝ)+L) < ‖v‖ →
    ∀ X : Observable, IsBoundedObservable X → DependsOn X (box r : Set Site) →
    ∀ Y : Observable, IsScalarProbe Y → DependsOn Y (box L : Set Site) →
      |Stress.Fixed.Gap.pairing law (polar 2 X) (QFTInfra.LatticeMaximalCorrelation.shift v Y)| ≤
        C * ((r:ℝ)/(L:ℝ))^q * prediction X r * prediction Y L

theorem bound (ht : Current.BoundedTwist) :
    ∃ q > (1:ℝ), ∃ C > (0:ℝ), ∃ k n, 0 < k ∧ Bound q C k n := by
  obtain ⟨q,C,k,hq,hC,hk,hg⟩ := gain free_at_chi ht
  obtain ⟨D,hD,hc⟩ := Stress.Fixed.Gap.Compact.productControl free_at_chi ht
  obtain ⟨n,hn⟩ := eventually_atTop.1 (hg.and (eventually_gt_atTop 0))
  refine ⟨q,hq,D^2*C*(Fintype.card Signs:ℝ),by positivity,k,n,hk,?_⟩
  intro r hr L hL hl v hv X hX hx Y hY hy
  have hp := polar_bounded 2 hX
  have hs := polar_support 2 hx
  have hw := internalAverage_dependsOn hs
  have hi := (show IsCylinderProbe (polar 2 X) from ⟨hp,_,hs⟩).internalAverage.orthogonal
  have hz := (mean_average free_at_chi hp).trans
    (polar_centered (NonGaussian.Threshold.reflected free_at_chi).1.cubic 2 hX)
  have he := (hn r hr).1 _ hp.internalAverage hw hi hz L hl
  rw [pairing_average free_at_chi hp (shift_scalar v hY)]
  have hb := he.trans (mul_le_mul_of_nonneg_left
    (average_price 2 hX (hn r hr).2 hx) (by positivity))
  refine (two_box hc hL hv hp.internalAverage hY.bounded
    (dependsOn_box_mono ((Nat.le_mul_of_pos_left _ hk).trans hl) hw) hy hb le_rfl).trans_eq ?_
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Delete.Exterior.Shell.Flux
