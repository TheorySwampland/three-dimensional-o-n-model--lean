module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Independent
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Raw.Law
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Reflection
import Mathlib.Tactic.Linarith

/-! Reflect the printed state and both chart coordinates. The raw kernel is invariant under the same orthogonal transformation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw

open Finset Network Network.Flow Network.Flow.Mark
open Calibration.Symmetry.Cube (spatial Coherent)
open Projection.Registration (Model)
open scoped Classical

variable {κ : Type} [Fintype κ] {F : Frame κ} {o : F.Tables} {t : Grade.Gain F o}
    {b : Book κ} {η : Wide} {C A Δ : ℝ}

set_option maxHeartbeats 1800000 in
theorem localAt_mirror (he : F.ends = b.ends) (hc : Coherent b)
    (p : Grade.Raw t b η C A Δ) (z : Atlas.Space) (g : Graph) :
    localAt p (Atlas.flip z) g.mirror = localAt p z g := by
  have hL : ∀ x, p.L (spatial Reflection.axis x) = p.L x := Calibration.Symmetry.Cube.Raw.law_turn Reflection.axis p.exchangeable p.conformal
  have hh := Reflection.program he hc p.right hL
    (a := draw (kinds g.word) g.word.2) (a' := draw (kinds g.word) g.mirror.word.2)
    (v := fun i => g.pole (pick (chained (kinds g.word)) i)) (z := z)
    (p := draw (kinds g.word) (g.place z).2)
    (p' := draw (kinds g.word) (g.mirror.place (Atlas.flip z)).2)
    (fun i => by
      let j := pick (Network.Flow.single (kinds g.word)) i
      change spatial Reflection.axis (token ℝ ((g.place z).2 j).pin) =
        token ℝ ((g.mirror.place (Atlas.flip z)).2 j).pin
      rw [Reflection.index,Reflection.leg])
    (fun i => Reflection.seat (g.word.2 (pick (chained (kinds g.word)) i)))
    (Reflection.order g z F.protect F.ratio.val)
  rw [localAt,localAt,Grade.Raw.L,Graph.as_fixed,Graph.as_fixed,Reflection.shape]
  exact (congrArg p.L hh.symm).trans (hL _)

theorem globalAt_mirror_of_protected
    {g : Graph} {m : Model F} (hf : Fit F) (he : F.ends = b.ends) (hc : Coherent b)
    (p : Grade.Raw t b η C A Δ) (hg : g.Protected m.guard F.ratio.val)
    (hi : g.Internal m.guard F.ratio.val)
    (hs : ∀ i, m.guard*g.finalScale F.ratio.val i ≤ 1) :
    globalAt p m g.mirror = globalAt p m g := by
  have hd : 2 ≤ m.guard := by linarith only [(Graph.span hf m.spacing).1,hf.one]
  let z := Graph.chosen m.guard F.ratio.val g
  have hz : ‖Atlas.flip z‖ = 1 := (Atlas.flip_norm z).trans (Graph.chosen_norm ..)
  have ht := Projection.Reflected.clearance (hg.chosen_clear hd F.ratio_ge hs)
  exact (independence p hf (Projection.Reflected.protect hg) m.spacing
    (Projection.Reflected.internal hi) hz ht
    (Projection.Reflected.small hs)).trans (localAt_mirror he hc p z g)

theorem globalAt_mirror {ι : Type} {x : ι → Atlas.Space} {I : Finset ι} {s : ℝ}
    {g : Graph} {m : Model F} (hf : Fit F) (he : F.ends = b.ends) (hc : Coherent b)
    (p : Grade.Raw t b η C A Δ) (hg : m.Valid x s I g)
    (hs : ∀ i, m.guard*g.finalScale F.ratio.val i ≤ 1) :
    globalAt p m g.mirror = globalAt p m g :=
  globalAt_mirror_of_protected (m := m) hf he hc p hg.2.1 hg.2.2.1 hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Mixed.Magnetic.Raw
end
