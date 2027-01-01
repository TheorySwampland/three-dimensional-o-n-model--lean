module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Port

/-! The exterior reading is zero off the allowed radial support. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout

open Network Network.Flow Function
open Slot (Local Mass Room pairing point)
open Letter.Period.Magnetic
open Symmetry.Cube (Cover probe)
open Initial.Place (Invariant)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hO : Symmetry.Cube.Cover F u O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

variable (L : Layout F u k) (i : Fin k)

def read (O : Family) (V : Fin k → Mass F u) :=
  probe h o O (L.product η h.fit.one h.upper V)

theorem separate_read (O : Family) : Initial.Separate (read h o L O) :=
  L.separate η h.fit.one h.upper (probe h o O) ⟨_,fun _ => rfl⟩

theorem mix (η : Wide) (i : Fin k) (x : Fin k → Local F u) (w : Local F u) :
    update (fun j => point η (x j)) i (point η w) = fun j => point η (update x i w j) := by
  funext j
  by_cases hj : j = i <;> simp [hj]

theorem cut {O : Family} (hr : L.room i = u) (x : Fin k → Local F u)
    (hx : ¬ L.fits x i) (M : Mass F u) :
    read h o L O (update (fun j => point η (x j)) i M) = 0 := by
  refine congrFun ((separate_read h o L O (fun j => point η (x j)) i).ext_point η Initial.Tested.zero ?_) M
  intro w
  rw [mix η i x w,read,L.product_point,ite_eq_right (mt (L.allowed_slot x i hr w).mp hx),map_zero]

include hO hi

theorem one_slot (ho : Open L i) (x : Fin k → Local F u) (hx : L.fits x i) (M : Mass F u) :
    read h o L O (update (fun j => point η (x j)) i M) = probe h o (socket L x i O) M := by
  have ht : Initial.Tested (probe h o (socket L x i O)) := ⟨_,fun _ => rfl⟩
  refine congrFun ((separate_read h o L O (fun j => point η (x j)) i).ext_point η ht ?_) M
  intro w
  rw [mix η i x w,read,L.product_point,ite_eq_left ((L.allowed_slot x i ho.ordinary w).mpr hx),
    probe,probe,Slot.pairing_point,Slot.pairing_point,F.put_slice]
  have hc := Symmetry.Cube.Cover.of_remote (socket_remote L x i hx h.fit.one hO ho) h.upper
  exact (hi _ _ _ (hc.join h.fit.one w) (hO.join h.fit.one _)
    (socket_nodes L x i O ho.ordinary hx w)).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Broad.Layout
end
