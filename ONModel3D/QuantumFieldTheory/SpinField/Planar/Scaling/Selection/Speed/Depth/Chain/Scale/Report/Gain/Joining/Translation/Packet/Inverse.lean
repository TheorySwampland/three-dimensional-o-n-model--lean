module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Choice

/-! Combining a separated row of choices is a bijection with the original packets. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

def Includes (m : ℕ) (H : ℝ) (S P : Finset (Finset Site)) :=
  ∀ D ⊆ S, Cluster m H D → output m D ∈ P

abbrev Rows (m : ℕ) (H : ℝ) (S P : Finset (Finset Site)) :=
  Σ T : ↥((blocks (lattice H)).families P), Choice m H S T.val

theorem values_unique (hc : Components m H C) {D E : Finset (Finset Site)}
    (hd : D ∈ C) (he : E ∈ C) (h : output m D = output m E) : D = E := by
  by_contra hn
  obtain ⟨y,hy⟩ := (hc.cluster D hd).2.1
  exact hc.separated D hd E he hn y hy y (h ▸ hy) ((lattice H).self _)

theorem select (hc : Components m H C) (hs : cover C ⊆ S) (hp : Includes m H S P) :
    ∃ p : Rows m H S P, ensemble p.2 = C := by
  let T := C.image (output m)
  have hD (D) (hd : D ∈ C) : D ⊆ S :=
    fun _ hi => hs (mem_cover.mpr ⟨D,hd,hi⟩)
  have ht : T ∈ (blocks (lattice H)).families P := by
    refine (blocks _).mem_families.mpr ⟨?_,?_⟩
    · intro Y hY
      obtain ⟨D,hD',rfl⟩ := mem_image.mp hY
      exact hp D (hD D hD') (hc.cluster D hD')
    intro Y hY Z hZ he
    obtain ⟨D,hD',rfl⟩ := mem_image.mp hY
    obtain ⟨E,hE',rfl⟩ := mem_image.mp hZ
    rcases eq_or_ne D E with rfl|hn
    · rfl
    exact he.resolve_right (fun h => h (hc.separated D hD' E hE' hn))
  have hex (Y : ↥T) : ∃ D ∈ C, output m D = Y.val := mem_image.mp Y.property
  choose d hd ho using hex
  let c : Choice m H S T := fun Y => ⟨d Y,mem_choices.mpr
    ⟨hD _ (hd Y),hc.cluster _ (hd Y),ho Y⟩⟩
  refine ⟨⟨⟨T,ht⟩,c⟩,?_⟩
  change ensemble c = C
  ext D
  rw [mem_ensemble]
  constructor
  · rintro ⟨Y,rfl⟩
    exact hd Y
  intro h
  let Y : ↥T := ⟨_,mem_image_of_mem (output m) h⟩
  exact ⟨Y,values_unique hc (hd Y) h (ho Y)⟩

variable (g : Geometry m H r u δ)

def join (g : Geometry m H r u δ) (p : Rows m H S P) : ↥(packets H S) :=
  ⟨assemble p.2,mem_packets.mpr ⟨within p.2,
    (components p.2 ((blocks _).mem_families.mp p.1.property).2).packet g⟩⟩

theorem bijective (hp : Includes m H S P) :
    Function.Bijective (join (S := S) (P := P) g) := by
  constructor
  · rintro ⟨T,c⟩ ⟨U,d⟩ he
    have ht := components c ((blocks _).mem_families.mp T.property).2
    have hu := components d ((blocks _).mem_families.mp U.property).2
    have hh := ht.unique hu (congrArg Subtype.val he)
    have htu : T = U := Subtype.ext (by rw [← outputs c,← outputs d,hh])
    subst U
    rw [choice_unique hh]
  rintro ⟨D,hD⟩
  obtain ⟨hs,hp'⟩ := mem_packets.mp hD
  obtain ⟨C,hc,h⟩ := hp'.decompose g
  obtain ⟨p,hp'⟩ := select hc (h.symm ▸ hs) hp
  exact ⟨p,Subtype.ext ((congrArg cover hp').trans h)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
