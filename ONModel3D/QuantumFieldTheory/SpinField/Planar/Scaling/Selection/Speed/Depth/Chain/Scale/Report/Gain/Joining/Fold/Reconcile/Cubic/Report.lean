module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Shell
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Survey.Iterate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Contact.Turn.Sensor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Start.Covariant

/-! Transport complete report records through the true block channel, including
channels that omit some offsets. Only the enclosing odd cube is rotated. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Finset Reference Meet
open Recovery.Layer.Band (Tree)
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Packet.Field.Symmetry (Compatible)
open Chain.Scale.Report.Gain.Carrier.Spin (carry site_inverse')
open Chain.Scale.Report.Gain.Carrier.Contact (push_turn)
open Survey (Index shell drawOne)
open scoped Classical

variable {A : Type} [Fintype A] {m G H : ℕ}
    {K : Channel (width m) A} {β : Group3 →* Equiv.Perm A}
    {a : Group3} {w w' : List Signal.Mark}

omit [Fintype A] in
theorem carry_apply (β : Group3 →* Equiv.Perm A) (a : Group3) (ω : Site → A) (i : Site) :
    carry β a ω (site a.1 i) = β a (ω i) := by
  rw [carry,site_inverse']

theorem reports (hc : Mixing.Interior K) (hk : Compatible β K)
    (a : Group3) (ω : Site → A) (t : ℕ) (i : Site) (x : A) :
    ((Tree.push (Terminal.rule hc))^[t] (drawOne K (carry β a ω)) (site a.1 i)).mass (β a x) =
      ((Tree.push (Terminal.rule hc))^[t] (drawOne K ω) i).mass x := by
  induction t generalizing i x with
  | zero =>
    have h := hk a (carry β a ω) i (β a x)
    have he : Restart.Layer.relabel (site a.1) (β a) (carry β a ω) = ω := by
      funext y
      rw [Restart.Layer.relabel,carry_apply,Equiv.symm_apply_apply]
    rw [he,Equiv.symm_apply_apply] at h
    exact h.symm
  | succ t ih =>
    rw [Function.iterate_succ_apply',Function.iterate_succ_apply']
    exact push_turn hc hk a ih i x

namespace Matching

variable (p : Matching a w w')

def record (β : Group3 →* Equiv.Perm A) (m G H : ℕ) :
    Survey.Record (shell m G H) w A ≃ Survey.Record (shell m G H) w' A :=
  p.order.piCongr (fun i => (p.region m G H i).arrowCongr (β a))

omit [Fintype A] in
theorem record_apply (o : Survey.Record (shell m G H) w A) (i : Index w)
    (z : ↥(shell m G H (w.get i)).2) :
    p.record β m G H o (p.order i) (p.region m G H i z) = β a (o i z) := by
  rw [record,Equiv.piCongr_apply_apply]
  change β a (o i ((p.region m G H i).symm (p.region m G H i z))) = _
  rw [Equiv.symm_apply_apply]

theorem margin (hc : Mixing.Interior K) (hk : Compatible β K)
    (o : Survey.Record (shell m G H) w A) (i : Index w) (ω : Site → A) :
    Survey.margin K (shell m G H) w' (p.record β m G H o) (p.order i)
      (fun z => carry β a ω z.val) =
    Survey.margin K (shell m G H) w o i (fun z => ω z.val) := by
  simp only [Survey.margin,Survey.draw,Survey.report_law hc,p.depth]
  symm
  refine Fintype.prod_equiv (p.region m G H i) _ _ fun z => ?_
  rw [p.record_apply]
  exact (reports hc hk a ω _ _ _).symm

theorem joint (hc : Mixing.Interior K) (hk : Compatible β K)
    (o : Survey.Record (shell m G H) w A) (ω : Site → A) :
    Survey.joint K (shell m G H) w' (p.record β m G H o) (fun z => carry β a ω z.val) =
    Survey.joint K (shell m G H) w o (fun z => ω z.val) := by
  symm
  exact Fintype.prod_equiv p.order _ _ fun i => (p.margin hc hk o i ω).symm

end Matching

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
