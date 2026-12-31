module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register.Shift


/-! Whole-period translations preserve the hard core, the total
number of sites, both stages of adjacency and the isolated inputs. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

def move (m : ℕ) (z : Site) (D : Finset (Finset Site)) : Finset (Finset Site) :=
  D.image (shift (width m • z))

theorem mem_move : Y ∈ move m z D ↔ ∃ X ∈ D, shift (width m • z) X = Y := mem_image

theorem shift_mem : shift (width m • z) X ∈ move m z D ↔ X ∈ D :=
  ⟨fun h => by
    obtain ⟨Y,hY,he⟩ := mem_move.mp h
    exact shift_injective _ he ▸ hY,fun h => mem_image_of_mem _ h⟩

theorem move_card (m : ℕ) (z : Site) (D : Finset (Finset Site)) :
    (move m z D).card = D.card :=
  card_image_of_injective _ (shift_injective _)

theorem move_cancel (m : ℕ) (z : Site) (D : Finset (Finset Site)) :
    move m (-z) (move m z D) = D := by
  simp only [move,image_image,smul_neg,Function.comp_def,shift_cancel,image_id']

theorem size_move (m : ℕ) (z : Site) (D : Finset (Finset Site)) :
    size (move m z D) = size D := by
  rw [size,move,sum_image (shift_injective _).injOn]
  simp only [shift_card,size]

theorem Packet.move (h : Packet H D) (m : ℕ) (z : Site) :
    Packet H (Register.move m z D) := by
  constructor
  · intro X hx
    obtain ⟨X,hX,rfl⟩ := mem_move.mp hx
    exact shifted (h.connected X hX) _
  intro X hX Y hY hne x hx y hy
  obtain ⟨X,hA,rfl⟩ := mem_move.mp hX
  obtain ⟨Y,hB,rfl⟩ := mem_move.mp hY
  obtain ⟨x,ha,rfl⟩ := mem_shift.mp hx
  obtain ⟨y,hb,rfl⟩ := mem_shift.mp hy
  rw [add_sub_add_left_eq_sub]
  exact h.apart _ hA _ hB (fun he => hne (congrArg _ he)) _ ha _ hb

theorem Packet.output_move (h : Packet H D) (m : ℕ) (z : Site) :
    output m (Register.move m z D) = shift z (output m D) := by
  ext y
  rw [mem_output,mem_shift]
  constructor
  · rintro ⟨X,hX,hx⟩
    obtain ⟨X,hA,rfl⟩ := mem_move.mp hX
    rw [title_shift m z (h.connected _ hA).1] at hx
    obtain ⟨x,hx,he⟩ := mem_shift.mp hx
    exact ⟨x,mem_output.mpr ⟨X,hA,hx⟩,he⟩
  rintro ⟨x,hx,rfl⟩
  obtain ⟨X,hX,hx⟩ := mem_output.mp hx
  exact ⟨_,shift_mem.mpr hX,by rw [title_shift m z (h.connected _ hX).1]; exact add_mem.mpr hx⟩

theorem Cluster.move (h : Cluster m H D) (z : Site) : Cluster m H (Register.move m z D) :=
  ⟨h.1.move m z,by rw [h.1.output_move]; exact shifted h.2 z⟩

theorem cluster_move : Cluster m H (move m z D) ↔ Cluster m H D := by
  refine ⟨fun h => ?_,fun h => h.move z⟩
  simpa only [move_cancel] using h.move (-z)

theorem alone_move : Alone m H (move m z D) (shift (width m • z) X) ↔ Alone m H D X := by
  constructor
  · intro h Y hY hne x hx y hy
    have hh := h _ (shift_mem.mpr hY) (fun hh => hne (shift_injective _ hh)) _ (add_mem.mpr hx)
      _ (add_mem.mpr hy)
    rwa [add_sub_add_left_eq_sub] at hh
  intro h Y hY hne x hx y hy
  obtain ⟨Y,hB,rfl⟩ := mem_move.mp hY
  obtain ⟨x,ha,rfl⟩ := mem_shift.mp hx
  obtain ⟨y,hb,rfl⟩ := mem_shift.mp hy
  rw [add_sub_add_left_eq_sub]
  exact h Y hB (fun he => hne (congrArg _ he)) x ha y hb

theorem isolated_move :
    Isolated m H (move m z D) (shift (width m • z) X) ↔ Isolated m H D X := by
  rw [Isolated,Isolated,shift_card,alone_move]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Acceleration.Register
end
