module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Vacant

/-! Fold the independent corrections at free parent sites into
the ordinary packet index. A single attachment step then sees
both the old activities and the new corrections. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift

open Finset Reference
open Acceleration.Register (Geometry Packet title output title_singleton singleton_connected reads)
open Translation.Packet (packets mem_packets)
open Stress.Fixed.Construction.Mesh.Root
open scoped Classical

variable {m : ℕ} {H r u δ : ℝ} {x y : Site} {A M X : Finset Site}
    {D S V : Finset (Finset Site)}

variable {E : Type*} [AddCommMonoid E] (f : Finset (Finset Site) → Finset Site → E)

def scatter (m : ℕ) (M : Finset Site) (f : Finset (Finset Site) → Finset Site → E)
    (D : Finset (Finset Site)) :=
  ∑ V ∈ D.powerset with Vacant m M V D, f V (output m (D \ V))

theorem scatter_eq (g : Geometry m H r u δ) (he : ∀ y ∈ M, marker m y ∈ S)
    (hv : V ∈ packets H S) :
    ∑ A ∈ (M \ output m V).powerset, f V A =
      ∑ D ∈ packets H S with Vacant m M V D, f V (output m (D \ V)) := by
  refine sum_bij (fun A _ => supplement m V A) ?_ ?_ ?_ ?_
  · intro A hA
    exact mem_filter.mpr ⟨supplement_mem g hv he (mem_powerset.mp hA),
      supplement_vacant (mem_powerset.mp hA)⟩
  · intro A hA B hB h
    exact (supplement_recover (mem_powerset.mp hA)).symm.trans
      ((congrArg (fun D => output m (D \ V)) h).trans (supplement_recover (mem_powerset.mp hB)))
  · intro D hD
    have h := (mem_filter.mp hD).2
    exact ⟨_,mem_powerset.mpr h.inside,h.recover⟩
  · intro A hA
    exact congrArg (f V) (supplement_recover (mem_powerset.mp hA)).symm

theorem scatter_total (g : Geometry m H r u δ) (he : ∀ y ∈ M, marker m y ∈ S) :
    (∑ V ∈ packets H S, ∑ A ∈ (M \ output m V).powerset, f V A) =
      ∑ D ∈ packets H S, scatter m M f D := by
  refine Eq.trans (sum_congr rfl fun V hv => scatter_eq f g he hv) ?_
  simp only [sum_filter]
  rw [sum_comm]
  refine sum_congr rfl fun D hD => ?_
  have he' : (packets H S).filter (fun V => Vacant m M V D) =
      D.powerset.filter (fun V => Vacant m M V D) := by
    ext V
    rw [mem_filter,mem_filter,mem_powerset]
    refine ⟨fun h => ⟨h.2.1,h.2⟩,fun h => ⟨?_,h.2⟩⟩
    obtain ⟨hd,hp⟩ := mem_packets.mp hD
    exact mem_packets.mpr ⟨h.1.trans hd,hp.mono h.1⟩
  rw [← sum_filter,he']
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
