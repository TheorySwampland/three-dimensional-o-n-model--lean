module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Relabel

/-! A bijection of the fine sites transports a marked packet with
its precise size, degree and probability. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration
open Acceleration.Register (Packet support size span region)
open scoped Classical

variable {X Y Z : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E : Finset (Finset Site)}

variable {p t : Marked}


theorem input_injective (f : Equiv.Perm Site) :
    Function.Injective (fun X : Finset Site => X.image f) :=
  Function.LeftInverse.injective (show Function.LeftInverse
    (fun X : Finset Site => X.image f.symm) (fun X : Finset Site => X.image f) from unmap f)

theorem carry_card (f : Equiv.Perm Site) (D : Finset (Finset Site)) :
    (carry f D).card = D.card :=
  card_image_of_injective _ (input_injective f)

theorem carry_size (f : Equiv.Perm Site) (D : Finset (Finset Site)) :
    size (carry f D) = size D := by
  rw [size,size,carry,sum_image (input_injective f).injOn]
  exact sum_congr rfl fun _ _ => card_image_of_injective _ f.injective

theorem carry_price (f : Equiv.Perm Site) (D : Finset (Finset Site)) :
    price (carry f D) = price D := by
  rw [price_product,price_product,carry,prod_image (input_injective f).injOn]
  refine prod_congr rfl fun X _ => ?_
  rw [card_image_of_injective X f.injective]

variable {f g : Equiv.Perm Site}
    (he : ∀ x, Block.index 0 m (f x) = g (Block.index 0 m x))

include he in
theorem title_image (v : Mark D) (hX : X ∈ D) :
    title m (transport f v) (X.image f) = (title m v X).image g := by
  rw [title,title,card_image_of_injective X f.injective,transported_pick _ _ hX]
  split
  · rw [image_singleton,he]
  rw [image_image,image_image]
  exact image_congr fun x _ => he x

include he in
theorem output_image (v : Mark D) :
    output m (transport f v) = (output m v).image g := by
  ext y
  constructor
  · intro hy
    obtain ⟨Y,hY,h⟩ := mem_output.mp hy
    obtain ⟨X,hX,rfl⟩ := mem_image.mp hY
    rw [title_image he v hX] at h
    exact image_subset_image (subset_output _ v hX) h
  intro hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨X,hX,hh⟩ := mem_output.mp hx
  refine mem_output.mpr ⟨_,carry_mem f hX,?_⟩
  rw [title_image he v hX]
  exact mem_image_of_mem _ hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
