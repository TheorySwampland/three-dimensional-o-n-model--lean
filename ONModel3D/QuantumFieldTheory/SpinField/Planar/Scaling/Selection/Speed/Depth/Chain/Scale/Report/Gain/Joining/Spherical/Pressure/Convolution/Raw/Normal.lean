module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw.Clip
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Spin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Plain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Polarity.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Collect
import Mathlib.Tactic.Linarith

/-! The clipped functional has the actual vacuum normalization and the
actual internal symmetry on every normal graph measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

open Mixed.Magnetic.Raw (globalAt)
variable [Fintype κ] {o : F.Tables} {l : Grade.Gain F o} {book : Mark.Book κ}
    {η : Wide} {C A Δ : ℝ} (p : Grade.Raw l book η C A Δ)
    {I : Type} {u : I → Atlas.Space} {t : Finset I} {B : ℝ}


open Critical
open scoped RealInnerProductSpace
open Eliminate (Label low averaged)
open Mark (negative)
open Mark.Orbit (polarity)
open Spherical.Projection.Polarity (neg)

namespace Priced

variable {p} (h : Priced p M u s t B)

theorem unit (ht : Symmetric M s h.table) (hf : Fit F)
    (h₀ : ∀ w : Flow.Family, w.1 = 0 → Mark.moment p.L w = 1) :
    read M s h.table ht 1 = 1 := by
  rw [← project_unit M s,read_project,h.actual (M.vacuum_valid u s t)]
  let w := Graph.chosen M.guard F.ratio.val vacuum
  exact (vacuum.plain w book p.L p.D hf (fun i => Fin.elim0 i)).trans
    (h₀ (vacuum.place w) rfl)

variable {Q : FieldLaw 2} {p₀ : ℝ}
    (sp : Spectrum Q Δ) (e : OrthonormalBasis κ ℝ (low Q Δ p₀))
    {c : κ → Label book.lo book.hi →₀ ℝ} {d : κ → Mobius.Table.Outside →₀ ℝ}
    (he : F.ends = book.ends) (hc : book.left = averaged sp.system sp.orthogonal e c)
    (hd : book.right = averaged sp.system sp.orthogonal e d)
    (hk : Mark.Keeps p.L negative) (hf : Fit F) (hs : M.radius*s ≤ 1)

include he hc hd hk hf hs in
theorem sign {g : Graph} (hg : M.Valid u s t g) :
    polarity negative g.word * globalAt p M g = globalAt p M g := by
  have h₂ : 2 ≤ M.guard := by linarith only [(Graph.span hf M.spacing).1,hf.one]
  let z := Graph.chosen M.guard F.ratio.val g
  have hz : ‖z‖ = 1 := Graph.chosen_norm ..
  have hw := hg.2.1.chosen_clear h₂ F.ratio_ge (fun i => (Mixed.Pocket.radius_bound hg i).trans hs)
  exact Spherical.Projection.Polarity.value sp e he hc hd hk p.right hf g z
    (hg.2.1.legal hw (Graph.span hf M.spacing).1 hf.one F.ratio_ge hz)

include he hc hd hk hf hs in
theorem even (x : N Graph) : N.eval _ (neg x) h.table = N.eval _ x h.table := by
  refine congrFun (test_raw M s (pull_neg h.table) (identity h.table) ?_) x
  intro g
  rw [Spherical.Projection.Polarity.neg_raw,map_smul,_root_.smul_apply,
    smul_eq_mul,h.raw]
  split
  next hg => exact sign sp e he hc hd hk hf hs hg
  exact mul_zero _

end Priced

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution.Raw
end
