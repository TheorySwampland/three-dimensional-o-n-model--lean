module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Mixture.Loss

/-! The finite mixing estimate for the true conditional angular
law implies uniform one-sided comparison and strict positivity of
the reference. No entropy estimate or inverse-density bound is used. -/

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

namespace Gibbs.Mixture

open Split (Mask Core Base Outer Rim separate paste)
open CenterPlane (observed observed_le)
open scoped ENNReal

variable (S : Mask h)

variable {ι : Type*} {u : Ultrafilter ι} {d : ι → ℕ} {V : ∀ i, Mask (d i)}

/-- The finite mixture criterion of the angular relay. It suffices
to use bounded reports, even without assuming an exact partition. -/
def Approximation (u : Ultrafilter ι) (V : ∀ i, Mask (d i)) : Prop :=
  ∀ ε > (0:ℝ), ∃ m : ℕ, ∀ᶠ i in u, ∃ A : Fin m → Report, loss (V i) A ≤ ε

theorem Approximation.resampling (ha : Approximation u V) : Resampling u V := by
  intro ε he
  obtain ⟨m,hm⟩ := ha _ (half_pos he)
  let δ := (ε/2)/(m+1:ℝ)
  have hd : 0 < δ := by unfold δ; positivity
  have hk : δ * ((m:ℝ)+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  refine ⟨δ,hd,?_⟩
  filter_upwards [hm] with i hi
  obtain ⟨A,hA⟩ := hi
  intro s _ hs hr
  exact (test_event _ A hs hd.le hr).trans (by linarith only [hk,hA,hd])

theorem Approximation.reference (ha : Approximation u V) (hd : ∀ i, 1 ≤ d i) :
    LowerTail u (fun i => (column (V i)).reference (hd i)) :=
  (ha.resampling.tight hd).lower

end Gibbs.Mixture

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
