module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Decompose.Choice
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Register.Separation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.InverseRegion

/-! Preserve every mark and its price when reversing a central choice. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw

open Finset Reference
open Precision.Count (Connected)
open Stress.Fixed.Construction.Mesh.Root
open Block (width width_pos)
open Acceleration.Register (Packet support size span region Geometry lattice mem_support subset_support)
open Translation.Vacuum (blocks touch distant)
open scoped Classical

variable {X Y Z M : Finset Site} {x y z : Site} {H r u δ : ℝ} {m k n : ℕ}
    {D E S T P V W : Finset (Finset Site)} {p q a b : Marked} {C C' : Finset Marked}


open Translation.Packet (central labels central_child contains)
variable {j N : ℕ} {U U' : ℕ → Finset Site}

theorem contained_choice (g : Geometry m H r u δ) {v : Mark D} (h : Packet H D)
    (hj : j < N/2) (hu : Translation.Packet.inside (output m v) (central m N (j+1))) :
    Translation.Packet.inside (support D) (central m N j) := by
  intro x hx
  obtain ⟨X,hX,hx⟩ := mem_support.mp hx
  obtain ⟨y,hy,hd⟩ := covered v hX (h.connected _ hX) g.positive.le m hx
  exact central_child g hj (hu _ (subset_output m v hX hy)) hd

theorem central_covers (g : Geometry m H r u δ) (hj : j < N/2)
    (hu : contains (U j) (central m N j)) (hy : Translation.Packet.inside Y (central m N (j+1))) :
    Covers m H Y (labels H U j) := by
  rintro p hc rfl
  have h := (contained_choice g hc.1 hj hy).subset hu
  intro X hX
  exact mem_filter.mpr ⟨mem_powerset.mpr ((subset_support hX).trans h),Acceleration.Register.connected (hc.1.connected X hX)⟩

theorem choices_subset (g : Geometry m H r u δ) (hj : j < N/2)
    (hu : contains (U j) (central m N j)) (hy : Translation.Packet.inside Y (central m N (j+1))) :
    choices m H (labels H U' j) Y ⊆ choices m H (labels H U j) Y := by
  intro p hd
  obtain ⟨_,hc,hp⟩ := mem_choices.mp hd
  exact mem_choices.mpr ⟨central_covers g hj hu hy p hc hp,hc,hp⟩

theorem central_sum {G : Type*} [AddCommMonoid G] [SMul ℝ G]
    (g : Geometry m H r u δ) (hj : j < N/2)
    (hu : contains (U j) (central m N j)) (hu' : contains (U' j) (central m N j))
    (ht : Translation.Packet.inside (support T) (central m N (j+1))) (f : Finset (Finset Site) → G) :
    (∑ c : Choice m H (labels H U j) T, cost c • f (assemble c)) =
      ∑ c : Choice m H (labels H U' j) T, cost c • f (assemble c) := by
  have he (Y : ↥T) :
      choices m H (labels H U j) Y.val = choices m H (labels H U' j) Y.val := by
    have h : Translation.Packet.inside Y.val (central m N (j+1)) :=
      fun x hx => ht x (subset_support Y.property hx)
    exact Subset.antisymm (choices_subset g hj hu' h) (choices_subset g hj hu h)
  let e : Choice m H (labels H U j) T ≃ Choice m H (labels H U' j) T :=
    Equiv.piCongrRight fun Y => Equiv.subtypeEquiv (Equiv.refl _) (fun p => by rw [he]; rfl)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Draw
end
