module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Trial.Gap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Socket
import Mathlib.Tactic.Linarith

/-! The retained word has a remote socket at every occupied
site. Both the strict outer margin and the pairwise gaps use the
same scales as the original calibrated column. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child

open Network Network.Flow Filter
open Network.Flow.Slot (scale scale_val Room)
open Acceleration.Menu (Size Fits location)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open QFTInfra.Foundation (Point)
open Critical
open scoped Classical Topology

variable {κ : Type} {F : Frame κ} {u γ d : ℝ} {θ : Wide} {j i m : ℕ}

open Acceleration.Menu (inner node_norm)

theorem center_bound (b : Size F d j i) (h : Room F u θ γ) (m : ℕ) (x : Point 2) :
    ‖location d (scale F j).val m x‖ + (scale F i).val < d/2 := by
  have he := mul_lt_mul_of_pos_left h.fit.tiny (scale F j).property
  unfold location Acceleration.Menu.picked
  rw [norm_smul_of_nonneg b.positive.le]
  have ht := mul_le_mul_of_nonneg_left
    (node_norm m (((scale F j).val / d) • x)) b.positive.le
  linarith only [ht,he,b.inner,b.positive,b.separate]

theorem template_open (b : Size F d j i) (h : Room F u θ γ) {p : Flow.Pattern}
    (hf : Fits F u d m j i p) (hc : clearance F d m j i p) (x : Fin p.size) :
    Letter.Period.Magnetic.Recovery.Full.Open (inner b h hf) x := by
  refine ⟨center_bound b h m (p.point x),?_⟩
  intro y hxy
  change (scale F i).val + (scale F i).val*u ≤ _
  refine le_trans ?_ (hc x y hxy)
  rw [two_mul]
  exact add_le_add le_rfl (mul_le_of_le_one_right (scale F i).property.le (h.upper.le.trans (by norm_num)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Chart.Child
end
