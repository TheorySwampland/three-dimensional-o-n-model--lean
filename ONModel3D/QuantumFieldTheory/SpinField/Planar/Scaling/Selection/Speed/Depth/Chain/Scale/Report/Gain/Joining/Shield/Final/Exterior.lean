module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final.Separate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Reversal.Input

/-! The part outside the parent mark has no deleted price, including on every subregion needed by the scalar inverse. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final

open Finset
open scoped Classical

open Translation.Reversal (divide recover recurrence Regular marginal convolution pressure diagonal)

variable {E F G : Type} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G]
    {t : ℂ} {a : Finset Site → ℂ}
    {X Y A B : Finset Site}

open Acceleration.Register (support lattice size mem_support apart_iff)
open Translation.Reversal (gas split_packet split_support support_split table normalizedPacket)
open Translation.Packet (Reading)

variable {D V P : Finset (Finset Site)} {H : ℝ}

open Acceleration.Register (Geometry output title_singleton mem_output)
open Stress.Fixed.Construction.Mesh.Root.Block (index)
open Translation.Packet (packets mem_packets labels remaining seedRegister outside)
open Translation.Vacuum (pieces distant)

variable {m : ℕ} {r u δ : ℝ} {Z M W : Finset Site} {T S : Finset (Finset Site)}

theorem remote (g : Geometry m H r u δ)
    (ht : Acceleration.Register.Packet H T)
    (ha : (lattice H).Apart (output m T) (M.image (index 0 m))) :
    (lattice H).Apart (support T) M := by
  refine (apart_iff g.positive.le).mpr fun x hx y hy => ?_
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  have hs : Acceleration.Register.Packet H {{y}} := by
    constructor
    · intro Y hY
      rw [mem_singleton.mp hY]
      exact Acceleration.Register.singleton_connected g.positive.le y
    intro Y hY Z hZ hn
    exact (hn ((mem_singleton.mp hY).trans (mem_singleton.mp hZ).symm)).elim
  have ho : output m {{y}} ⊆ M.image (index 0 m) := by
    intro z hz
    obtain ⟨Y,hY,hz⟩ := mem_output.mp hz
    rw [mem_singleton.mp hY,title_singleton,mem_singleton] at hz
    exact hz.symm ▸ mem_image_of_mem (index 0 m) hy
  exact Acceleration.Register.distinct g ht hs (ha.restrict Subset.rfl ho) hX
    (mem_singleton_self _) hx (mem_singleton_self y)

theorem kept (hH : 0 ≤ H) (hx : X ⊆ Z) (ha : (lattice H).Apart X M) :
    Translation.Reversal.split H X ⊆ outside H Z M := by
  intro P hp
  have hs := split_sub hp
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (hs.trans hx),?_⟩,ha.restrict hs Subset.rfl⟩
  exact Acceleration.Register.connected ((split_packet hH X).connected _ hp)

theorem first {B : Type} [MeasurableSpace B] (Z : Translation.Tilt B)
    (hH : 0 ≤ H) (M W : Finset Site) :
    remaining Z hH (seedRegister m M) W = outside H Z.zone (M ∪ W) := by
  ext P
  simp only [remaining,outside,distant,pieces,mem_filter,mem_powerset,Translation.Packet.seed_current]
  constructor
  · rintro ⟨hp,hh⟩
    exact ⟨⟨fun x hx => ((Translation.Packet.remote_iff hH).mp (hp hx)).1,hh⟩,
      (apart_iff hH).mpr (fun x hx => ((Translation.Packet.remote_iff hH).mp (hp hx)).2)⟩
  rintro ⟨⟨hp,hh⟩,ha⟩
  exact ⟨fun x hx => (Translation.Packet.remote_iff hH).mpr
    ⟨hp hx,(apart_iff hH).mp ha _ hx⟩,hh⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Final
end
