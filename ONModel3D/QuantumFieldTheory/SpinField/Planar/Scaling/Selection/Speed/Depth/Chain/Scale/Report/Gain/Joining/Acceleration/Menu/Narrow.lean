module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu.Clip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The half-grid choice leaves enough room for entire
compressed child graphs in the actual cell. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu

open Filter
open scoped Topology

open Critical Network Network.Flow
open Network.Flow.Slot (Mass Room Placement Local scale)
open QFTInfra.Foundation (Point radius)
open Stress.Fixed.Construction.Mesh.Root (embed nearest phase phase_mem)
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Recovery.Layer.Match
open Letter.Period.Magnetic.Packing (Grid)
open Letter.Period.Magnetic.Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ r : ℝ} {η : Wide} {h : Room F u η γ}
    {m j n : ℕ}


open Letter.Period.Magnetic (N)
open Support (Space Fiber Carrier)
variable {v : ℝ} {θ : Wide} {p : Flow.Pattern}

theorem node_norm (m : ℕ) (z : Point 2) :
    ‖Stair.point m (node m z).val‖ ≤ 1/4 := by
  have hw : (0:ℝ) < width m := Nat.cast_pos.mpr (width_pos _)
  have hi : 4*((m/2:ℕ):ℝ) ≤ width m := by
    exact_mod_cast (show 4*(m/2) ≤ width m by unfold width; omega)
  rw [Stair.point,norm_smul_of_nonneg (inv_pos.mpr hw).le,embed_norm,
    inv_mul_le_iff₀ hw]
  linarith only [hi,mem_box_norm.mp (node_inside m z)]

theorem Size.cost_inside (b : Size F r j n) (h : Room F u η γ) (x : Point 2) :
    ‖location r (scale F j).val m x‖ + (scale F n).val*u ≤ r/2 := by
  have he := mul_lt_mul_of_pos_left h.fit.tiny (scale F j).property
  have hs := mul_lt_mul_of_pos_left h.upper (scale F n).property
  unfold location picked
  rw [norm_smul_of_nonneg b.positive.le]
  have ht := mul_le_mul_of_nonneg_left
    (node_norm m (((scale F j).val / r) • x)) b.positive.le
  linarith only [ht,hs,he,b.inner,b.positive,b.separate]

def inner (b : Size F r j n) (h : Room F u η γ) (hf : Fits F u r m j n p) :
    Layout F u (r/2) p.size :=
  ⟨hf.layout.center,hf.layout.scale,hf.layout.small,hf.layout.period,
    fun i => b.cost_inside h (p.point i),hf.layout.apart⟩

theorem retained (b : Size F r j n) (h : Room F u η γ) (hf : Fits F u r m j n p)
    (x : Fin p.size → Local F u) :
    Slot.ValidLocal F (r/2) (hf.layout.assemble x).val :=
  (inner b h hf).valid x

theorem restricted (b : Size F r j n) (h : Room F u η γ) (hf : Fits F u r m j n p)
    (x : Fin p.size → Mass F u) :
    clip (r/2) r (hf.layout.product θ h.fit.one h.upper x) =
      Support.toSingle r ((inner b h hf).product θ h.fit.one h.upper x) := by
  apply N.ext
  intro g
  let z := N.tensor (Local F u) p.size x
  change N.eval _ (clip (r/2) r (hf.layout.move θ h.fit.one h.upper z)) g =
    N.eval _ (Support.toSingle r ((inner b h hf).move θ h.fit.one h.upper z)) g
  rw [clip,Support.toSingle,N.eval_reindex,N.eval_reindex,Layout.move,Layout.move,
    N.eval_push,N.eval_push]
  refine congrArg (N.eval _ z) (Network.Table.ext fun a => ?_)
  rw [N.pull_apply,N.pull_apply,N.pre_apply,N.pre_apply]
  have he : restrictLabel (r/2) r (hf.layout.assemble a) =
      Support.single r ((inner b h hf).assemble a) :=
    Subtype.ext (ite_eq_left (retained b h hf a))
  rw [he]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Menu
end
