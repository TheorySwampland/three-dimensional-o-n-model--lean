module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Read

/-! Release an ordinary slot for arbitrary input measures. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout

open Network Network.Flow Function
open Slot (Local Mass Room point)
open Letter.Period.Magnetic
open Symmetry.Cube (Cover)
open Initial.Window (shrink shrink_point)
open Initial.Place (Invariant)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k d : ℕ}
    (h : Room F u η γ) (o : F.Tables)
    {L T : Layout F u k} {i : Fin k}

structure Aligned (L T : Layout F u k) (i : Fin k) (d : ℕ) : Prop where
  room : T.room = L.room
  center : T.center = L.center
  other : ∀ j, j ≠ i → T.scale j = L.scale j
  scale_eq : T.scale i = L.scale i * Slot.scale F d

variable (e : Aligned L T i d) (x : Fin k → Local F u) (O : Family)

include e

theorem aligned (hr : L.room i = u) (M : Mass F u) :
    read h o T O (update (fun j => point η (x j)) i M) =
      read h o L O (update (fun j => point η (x j)) i (shrink h d M)) := by
  have hs : Initial.Tested (fun y => read h o L O
      (update (fun j => point η (x j)) i (shrink h d y))) := by
    obtain ⟨f,hf⟩ := separate_read h o L O (fun j => point η (x j)) i
    obtain ⟨g,hg⟩ := Initial.Window.shrink_tested h d f
    exact ⟨g,fun y => (hf _).trans (hg y)⟩
  refine congrFun ((separate_read h o T O (fun j => point η (x j)) i).ext_point η hs ?_) M
  intro w
  have ht : T.room i = u := by rw [e.room,hr]
  rw [shrink_point,read,read,mix,mix,T.product_point,L.product_point]
  have hf : T.fits x i ↔ L.fits x i := by rw [fits,fits,e.room]
  by_cases hx : L.fits x i
  · rw [ite_eq_left ((T.allowed_slot x i ht _).mpr (hf.mpr hx)),ite_eq_left ((L.allowed_slot x i hr _).mpr hx)]
    refine congrArg (fun z => Symmetry.Cube.probe h o O (point η z)) ?_
    apply Subtype.ext
    rw [T.assembled _ ((T.allowed_slot x i ht _).mpr (hf.mpr hx)),L.assembled _ ((L.allowed_slot x i hr _).mpr hx)]
    refine congrArg Placement.stack (funext fun j => ?_)
    rw [pieces,pieces,e.center]
    by_cases hj : j = i
    · subst j
      rw [update_self,update_self,e.scale_eq,Placement.place,Placement.place,
        Initial.Window.reduced,Mark.scale_scale]
    rw [update_of_ne hj,update_of_ne hj,e.other j hj]
  rw [ite_eq_right (mt (hf.mp ∘ (T.allowed_slot x i ht _).mp) hx),
    ite_eq_right (mt (L.allowed_slot x i hr _).mp hx)]

theorem replace (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))
    (ho : Open L i) (V : Fin k → Mass F u) {a b : Mass F u}
    (hs : Release.Same h o d a b) (hO : Symmetry.Cube.Cover F u O) :
    read h o L O (update V i a) = read h o T O (update V i b) := by
  refine Initial.Place.mixed η i a b (separate_read h o L O) (separate_read h o T O) (fun z => ?_) V
  rw [aligned h o e z O ho.ordinary]
  by_cases hz : L.fits z i
  · rw [one_slot h o hO hi L i ho z hz,one_slot h o hO hi L i ho z hz]
    exact (hs _ (socket_remote L z i hz h.fit.one hO ho)).symm
  rw [cut h o L i ho.ordinary z hz,cut h o L i ho.ordinary z hz]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout
end
