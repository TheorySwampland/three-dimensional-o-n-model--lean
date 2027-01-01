module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube.Socket
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Gap.Release.Read

/-! Comparison by all mixed exterior readings is compatible with
insertion at a single child. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube

open Network Network.Flow Function
open Slot (Local Mass Room pairing point)
open Letter.Period.Magnetic
open Letter.Period.Magnetic.Recovery.Full (socket socket_nodes)
open Initial.Place (Invariant)
open Placement (Layout)
open scoped Classical

variable {κ : Type} {F : Frame κ} {u γ : ℝ} {η : Wide} {k : ℕ}
    (h : Room F u η γ) (o : F.Tables)
    {O : Family} (hO : Cover F u O)
    (hi : Invariant F (Flow.value F.cost F.period_pos o η.width))

def probe (O : Family) := pairing h.fit.one h.upper η O o (F.slice o η.width)

def Same (x y : Mass F u) :=
  ∀ O, Cover F u O → probe h o O x = probe h o O y

variable (L : Layout F u u k) (i : Fin k)

def read (O : Family) (V : Fin k → Mass F u) :=
  probe h o O (L.product η h.fit.one h.upper V)

theorem separate (O : Family) : Initial.Separate (read h o L O) :=
  fun V i => Initial.product_tested L η h.fit.one h.upper V i
    (Slot.readAt h.fit.one h.upper η O o (F.slice o η.width))

include hO hi

theorem one_slot (x : Fin k → Local F u) (M : Mass F u) :
    read h o L O (update (fun j => point η (x j)) i M) = probe h o (socket L x i O) M := by
  have ht : Initial.Tested (probe h o (socket L x i O)) := ⟨_,fun _ => rfl⟩
  refine congrFun ((separate h o L O (fun j => point η (x j)) i).ext_point η ht ?_) M
  intro w
  have he : update (fun j => point η (x j)) i (point η w) = fun j => point η (update x i w j) := by
    funext j
    by_cases hj : j = i <;> simp [hj]
  rw [he,read,L.product_point,probe,probe,Slot.pairing_point,Slot.pairing_point,F.put_slice]
  exact (hi _ _ _ ((socket_cover L x i h.fit.one hO).join h.fit.one w)
    (hO.join h.fit.one _) (socket_nodes L x i O w)).symm

theorem single {a b : Mass F u} (hs : Same h o a b) (V : Fin k → Mass F u) :
    read h o L O (update V i a) = read h o L O (update V i b) := by
  refine Initial.Place.mixed η i a b (separate h o L O) (separate h o L O) (fun x => ?_) V
  rw [one_slot h o hO hi L i x,one_slot h o hO hi L i x]
  exact hs _ (socket_cover L x i h.fit.one hO)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Calibration.Symmetry.Cube
end
