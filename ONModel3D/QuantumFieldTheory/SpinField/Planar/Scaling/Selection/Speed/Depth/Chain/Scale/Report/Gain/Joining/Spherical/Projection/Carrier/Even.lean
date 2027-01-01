module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Carrier.Rule
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Layer.Gate

/-! Center only the even input. The measured spherical
representative and the formal low representative have identical
regular readings after the gate. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

namespace Carrier

variable {E G U V : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup U] [NormedSpace ℝ U]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {C : ℝ}

variable {J W : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    {P : E →L[ℝ] U} {S : U →L[ℝ] E} {L : U →L[ℝ] U} {T : E →L[ℝ] E}
    {D : State E G →L[ℝ] State E G} {K r R : ℝ}
    {a : Projection.Section E V} {b : Projection.Section U J}

open QFTInfra.Foundation (Point)
open Tower

variable {o : Projection.Section E W} {A : J ≃L[ℝ] J}
    {z : Point 2} {c : ℝ}

def ingress (a : Projection.Section E V) (o : Projection.Section E W) :=
  a.push.comp (Gate.enter a o)

variable (u : Entry G (ingress a o) (Gate.rep a o (a.insert b S)) R)
    (v : Entry G o.pull ((ingress a o).comp (Gate.rep a o (a.insert b S))) R)

theorem even (w : Tracks P S L T D K r) (hr : 0 ≤ r)
    (hf : a.Fits b P) (h : ∀ x, P (S x) = x) (g : Gate a o)
    (hA : ∀ y, L (b.push y) = b.push (A y)) (hi : r*‖A.symm.toContinuousLinearMap‖ ≤ 1)
    (Y : J →L[ℝ] E)
    (hy : ∀ y, T (a.push (a.insert b S y)) = Y (A y))
    (hc : ‖z‖ ≤ c → ‖1-(Gate.low a o (a.read b P)).comp (o.pull.comp Y)‖ ≤ 1/2) :
    Aligned (Gate.low a o (a.read b P)) (Gate.rep a o (a.insert b S)) (Gate.send a o T)
      (pass u v D) z r c (estimateCost a b S K R) := by
  let q := Gate.low a o (a.read b P)
  let s := Gate.rep a o (a.insert b S)
  have hz : ∀ x, q x = 0 → P (ingress a o x) = 0 :=
    fun _ he => hf.high (x := Gate.enter a o _) he
  have hs : ∀ y, ingress a o (s y) = a.push (a.insert b S y) :=
    fun y => congrArg a.push (g.retract _)
  let l := layer u v w hr hf h hz hs (g.project _ _ (hf.project h)) A hA hi
  refine aligned l (zero_le_one.trans (le_max_left ..))
    (fun y => pass_reg u v _ w (u.rep y)) fun he => ?_
  have hm : ∀ y, o.pull (T (ingress a o (s y))) = (o.pull.comp Y) (A y) :=
    g.action _ _ hy
  change ‖1-(coordinate q).comp (Tracks.shape (pass u v D) s A)‖ ≤ _
  rw [shape_read u v w A _ hm]
  exact hc he

end Carrier


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
