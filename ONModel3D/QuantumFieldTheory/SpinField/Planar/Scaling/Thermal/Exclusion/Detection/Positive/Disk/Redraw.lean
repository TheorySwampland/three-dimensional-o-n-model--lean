module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Locate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Tight

/-! Reduce the conditional tail to a probability comparison for
one ordinary redraw of the interior. The comparison is needed only
for open events on the magnetic plane. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base Outer separate paste radial density rim trial readings)

variable (S : Mask h)

open CenterPlane (observed)

def Compares (δ ε : ℝ) : Prop :=
  ∀ s : Set (SpinConfiguration 2), IsOpen s → MeasurableSet[observed 2 (plane 0)] s →
    (∀ σ, redraw S s σ ≤ δ) → vacuum.real s ≤ ε

theorem Compares.tail {S : Mask h} {K ε : ℝ}
    (hc : Compares S (K^2)⁻¹ (ε^2)) (hh : 1 ≤ h) (hk : 0 < K) (he : 0 ≤ ε) :
    tail S hh K ≤ ε := by
  have hb := (Split.dense_trials h).induction_on
    (p := fun x => excess S hh K x ≤ dist x origin + ε) origin
    (isClosed_le (excess_continuous S hh K) (by fun_prop))
  suffices excess S hh K origin ≤ dist origin origin + ε by
    rw [dist_self,zero_add] at this
    exact this
  refine hb fun F => ?_
  have hm := hc _ (exceeds_open S F.val K) (exceeds_measurable S F.property K)
    (rare S F.val hk)
  exact (locate S hh F.property hk.le).trans (part_dist _ _ he hm)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {V : ∀ i, Mask (d i)}

/-- For an open plane event, a uniformly small chance under a
single interior redraw implies a small probability in the original
critical state. This hypothesis involves only lattice probabilities. -/
def Resampling (u : Ultrafilter ι) (V : ∀ i, Mask (d i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ δ > (0:ℝ), ∀ᶠ i in u, Compares (V i) δ ε

theorem Resampling.tight (hr : Resampling u V) (hd : ∀ i, 1 ≤ d i) :
    Tight u V hd := by
  intro ε he
  obtain ⟨δ,hδ,hh⟩ := hr (ε^2) (by positivity)
  let K := (Real.sqrt δ)⁻¹
  have hk : 0 < K := by unfold K; positivity
  have heq : (K^2)⁻¹ = δ := by
    unfold K
    rw [inv_pow,inv_inv,Real.sq_sqrt hδ.le]
  refine ⟨K,hk.le,?_⟩
  filter_upwards [hh] with i hi
  rw [← heq] at hi
  exact hi.tail (hd i) hk he.le

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
