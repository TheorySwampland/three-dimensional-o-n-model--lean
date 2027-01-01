module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Swap
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Full.Align

/-! At an open slot the moved replacement is interchangeable with
the raw letter even for an exterior containing earlier neighbours. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Function
open Slot (Local Mass Room point)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (Aligned socket Open)
open Initial.Window (shrink shrink_point)
open Initial.Place (Invariant)
open Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k d : ℕ}
    (h : Room F u η γ) (o : F.Tables)
    {L T : Layout F u u k} {i : Fin k} (e : Aligned L T i d)
    (x : Fin k → Local F u) (O : Family)

include e

theorem aligned (M : Mass F u) :
    read h o T O (update (fun j => point η (x j)) i M) =
      read h o L O (update (fun j => point η (x j)) i (shrink h d M)) := by
  have hs : Initial.Tested (fun y => read h o L O
      (update (fun j => point η (x j)) i (shrink h d y))) := by
    obtain ⟨f,hf⟩ := separate h o L O (fun j => point η (x j)) i
    obtain ⟨g,hg⟩ := Initial.Window.shrink_tested h d f
    exact ⟨g,fun y => (hf _).trans (hg y)⟩
  refine congrFun ((separate h o T O (fun j => point η (x j)) i).ext_point η hs ?_) M
  intro w
  have hv (w : Local F u) : update (fun j => point η (x j)) i (point η w) =
      fun j => point η (update x i w j) := by
    funext j
    by_cases he : j = i <;> simp [he]
  rw [shrink_point,read,read,hv,hv,T.product_point,L.product_point,e.atom h]

theorem replace (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (ho : Open L i) (V : Fin k → Mass F u) {a b : Mass F u}
    (hs : Gap.Release.Same h o d a b) :
    Same h o (L.product η h.fit.one h.upper (update V i a))
      (T.product η h.fit.one h.upper (update V i b)) := by
  intro O hO
  refine Initial.Place.mixed η i a b (separate h o L O) (separate h o T O) (fun z => ?_) V
  rw [aligned h o e z O,one_slot h o hO hi L i z,one_slot h o hO hi L i z]
  exact (hs _ (socket_remote L z i h.fit.one hO ho)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
