module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift.Vacancy
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Singleton

/-! Store the free parent contribution on the assignment space
of its designated central child. The product norm charges it once
locally, with no factor for the alphabet. -/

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

open Activity

variable {B E : Type} [Fintype B] [NormedAddCommGroup E]
    (C : Site → B → E)

def markerEquiv (B : Type) (m : ℕ) (y : Site) : (↥(marker m y) → B) ≃ B where
  toFun c := c ⟨Block.center 0 m y,mem_singleton_self _⟩
  invFun b _ := b
  right_inv _ := rfl
  left_inv c := funext fun x => congrArg c (Subtype.ext (mem_singleton.mp x.property).symm)

def reserve (m : ℕ) (M : Finset Site) (C : Site → B → E) (X : Finset Site) :
    Activity B E X :=
  if h : ∃ y ∈ M, X = marker m y then
    cast (congrArg (Activity B E) h.choose_spec.2.symm)
      (C h.choose ∘ markerEquiv B m h.choose)
  else 0

omit [Fintype B] in
theorem reserve_eq (hy : y ∈ M) (m : ℕ) :
    reserve m M C (marker m y) = C y ∘ markerEquiv B m y := by
  have he : ∃ z ∈ M, marker m y = marker m z := ⟨y,hy,rfl⟩
  have hk (z : Site) (h : marker m y = marker m z) :
      cast (congrArg (Activity B E) h.symm) (C z ∘ markerEquiv B m z) =
        C y ∘ markerEquiv B m y := by
    obtain rfl := marker_injective m h
    rfl
  rw [reserve,dite_eq_left he]
  exact hk _ he.choose_spec.2

omit [Fintype B] in
theorem reserve_zero (hx : X ∉ M.image (marker m)) :
    reserve m M C X = 0 := by
  rw [reserve,dite_eq_right]
  rintro ⟨y,hy,rfl⟩
  exact hx (mem_image_of_mem _ hy)

theorem reserve_sum (h : ∀ y ∈ M, ∑ a, C y a = 0) (m : ℕ) (X : Finset Site) :
    ∑ c, reserve m M C X c = 0 := by
  by_cases hx : X ∈ M.image (marker m)
  · obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [reserve_eq C hy m]
    exact (Fintype.sum_equiv (markerEquiv B m y) (C y ∘ markerEquiv B m y) (C y) (fun _ => rfl)).trans (h y hy)
  simp [reserve_zero C hx]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Lift
end
