module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Entries

/-! A signed square needs only weak matrix readings and two
vacuum norms. Exterior cyclicity then gives simultaneous strong
realization on every physical input. -/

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

namespace Cone

open Selection.Threshold (Fiber)
open Positive.Cross (Frame)
open Cross.Plane (State)

variable {ι : Type*} {u : Ultrafilter ι} {P : Fiber} {F : Frame P (u : Filter ι)}
  {v w : ι → State} {x y z : P.E}


open Split (Carries)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)

variable {R : (ι → State) → P.E → Prop}
  {Y : ι → State →L[ℝ] State} {A : P.E →L[ℝ] P.E}

open Split (Total actual Mask Operator norm_actual)

variable [CompleteSpace P.E] {o : P.E} {d : ι → ℕ} {hd : ∀ i, 1 ≤ d i}
  {S : ∀ i, Mask (d i)} {B : ∀ i, Operator (S i)}

theorem Entries.local_acts (hr : Entries R u Y A) (ht : Tests F R)
    (ho : R (fun _ => origin) o) (he : Total F hd)
    (hl : ∀ i, (extension (hd i)).Local (Y i))
    (hl' : ∀ i, (extension (hd i)).Local (adjoint (Y i))) (hb : ∀ i, ‖Y i‖ ≤ 1)
    (hf : Tendsto (fun i => ‖Y i origin‖) (u : Filter ι) (𝓝 ‖A o‖))
    (hg : Tendsto (fun i => ‖adjoint (Y i) origin‖) (u : Filter ι) (𝓝 ‖adjoint A o‖))
    (hp : ∀ x ∈ P.positive, A x ∈ P.positive) : Acts F Y A := by
  refine hr.acts ht (he.carries hl hb ⟨_,ht.saturate (hr _ _ ho) hf⟩)
    (he.carries hl' ?_ ⟨_,ht.saturate (hr.reverse _ _ ho) hg⟩) hp
  intro i
  rw [ContinuousLinearMap.adjoint.norm_map]
  exact hb i

theorem Entries.signed (hr : Entries R u (fun i => actual (hd i) (B i)) A)
    (ht : Tests F R) (ho : R (fun _ => origin) o) (he : Total F hd)
    (hf : Tendsto (fun i => ‖actual (hd i) (B i) origin‖) (u : Filter ι) (𝓝 ‖A o‖))
    (hg : Tendsto (fun i => ‖adjoint (actual (hd i) (B i)) origin‖)
      (u : Filter ι) (𝓝 ‖adjoint A o‖))
    (hp : ∀ x ∈ P.positive, A x ∈ P.positive) :
    Acts F (fun i => actual (hd i) (B i)) A := by
  refine hr.local_acts ht ho he (fun i => (extension (hd i)).local_act _) ?_
    (fun _ => norm_actual _ _) hf hg hp
  intro i
  rw [← Split.actual_dual]
  exact (extension (hd i)).local_act _

end Cone

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
