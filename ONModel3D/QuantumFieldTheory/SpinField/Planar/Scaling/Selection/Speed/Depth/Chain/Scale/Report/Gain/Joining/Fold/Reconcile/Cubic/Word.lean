module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Reconcile.Cubic.Scene
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Contact.Survey

/-! A rotated word remains ready with the original aperture, depth and all
reference distances. The change of the chosen origin is common to every atom. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic

open Network Network.Diagram
open Recovery.Letter.Restart.Symmetry (Group3 point_linear)
open Chain.Scale.Report.Gain.Joining.Calibration.Symmetry
open Magnetic.Word.Geometry (Ready Safe scene)
open QFTInfra.Foundation (Point radius)
open scoped Classical

namespace Motion

variable {s s' : Shape} {x : Data s} {y : Data s'} {a : Group3}
    {B ε : ℝ} {j : ℕ} {w : Multiset (Cut.Atom s)} (p : Motion a x y)

theorem distance (B : ℝ) (u v : Cut.Atom s) :
    radius (Geometry.loc B y (p.atom u) - Geometry.loc B y (p.atom v)) =
      radius (Geometry.loc B x u - Geometry.loc B x v) := by
  rw [p.loc,p.loc,← map_sub,Cube.radius_spin]

theorem safe (hw : Safe B ε x w) : Safe B ε y (w.map p.atom) := by
  refine ⟨?_,hw.nodup.map p.atom.injective,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
    exact (p.allowed _).mpr (hw.allowed u hu)
  intro z hz t ht hzt
  obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp ht
  rw [Geometry.Apart,p.unit,p.unit,p.distance]
  exact hw.apart u hu v hv (fun e => hzt (congrArg p.atom e))

def offset (a : Group3) (B : ℝ) {s s' : Shape} (x : Data s) (y : Data s') : Point 2 :=
  point_linear a.1 (Signal.shift B x) - Signal.shift B y

theorem place (B : ℝ) (u : Cut.Atom s) :
    Signal.place B y (p.atom u) =
      offset a B x y + point_linear a.1 (Signal.place B x u) := by
  rw [Signal.place,Signal.place,p.loc,map_sub,offset]
  abel

variable {κ : Type} {F : Flow.Frame κ} {t t' : F.Tone} {v : Contact.Words t}

theorem ready (p : Motion a (scene t) (scene t')) (h : Ready ε t j v) :
    Ready ε t' j (v.map p.atom) := by
  refine ⟨p.safe h.safe,by rw [Multiset.card_map]; exact h.length,?_,?_⟩
  · intro z hz
    obtain ⟨u,hu,rfl⟩ := Multiset.mem_map.mp hz
    rw [p.unit]
    exact h.units u hu
  intro z hz u hu
  obtain ⟨w,hw,rfl⟩ := Multiset.mem_map.mp hz
  obtain ⟨v,hv,rfl⟩ := Multiset.mem_map.mp hu
  rw [p.distance]
  exact h.positions w hw v hv

end Motion

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Reconcile.Cubic
end
