module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Cone
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet.Preserve

/-! All inverse choices of a central higher packet use exactly the same list of lower supports in both finite domains. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet

open Reference Finset
open Acceleration.Register
open Vacuum (blocks cover)
open scoped Classical Topology


variable {m : ℕ} {H r u δ : ℝ} {S P D T : Finset (Finset Site)}
    {C : Finset (Finset (Finset Site))} {Y : Finset Site}

open Vacuum (available distant)
variable {M : Finset Site}

open Shield.Frontier.Letter (Mesh Register)
open Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Precision.Count (Connected)
open Real (exp)

open Vacuum (hits edges)
open Shield.Frontier.Letter (Attached)
variable {j k p : ℕ} {V : Finset (Finset Site)} {X : Finset Site}

open Vacuum (pieces)
variable {ℓ n : ℕ} {U U' : ℕ → Finset Site}

variable {D' : Finset (Finset Site)} {a e h : ℕ} {f g : Leaf} {B b c : ℝ}

open Filter
local notation "base" => (width m : ℝ)
variable {N : ℕ} {x : Site}

variable {S' : Finset (Finset Site)} {y : Site}

theorem choices_subset (g : Geometry m H r u δ) (hj : j < N/2)
    (hu : contains (U j) (central m N j)) (hy : inside Y (central m N (j+1))) :
    choices m H (labels H U' j) Y ⊆ choices m H (labels H U j) Y := by
  intro D hd
  obtain ⟨hD,hc,rfl⟩ := mem_choices.mp hd
  have h := (contained_choice g hc.1 hj hy).subset hu
  refine mem_choices.mpr ⟨fun X hX => ?_,hc,rfl⟩
  exact mem_filter.mpr ⟨mem_powerset.mpr ((subset_support hX).trans h),
    (mem_filter.mp (hD hX)).2⟩

theorem central_sum {E : Type*} [AddCommMonoid E]
    (g : Geometry m H r u δ) (hj : j < N/2)
    (hu : contains (U j) (central m N j)) (hu' : contains (U' j) (central m N j))
    (ht : inside (support T) (central m N (j+1))) (f : Finset (Finset Site) → E) :
    (∑ c : Choice m H (labels H U j) T, f (assemble c)) =
      ∑ c : Choice m H (labels H U' j) T, f (assemble c) := by
  have he (Y : ↥T) :
      choices m H (labels H U j) Y.val = choices m H (labels H U' j) Y.val := by
    have h : inside Y.val (central m N (j+1)) :=
      fun x hx => ht x (subset_support Y.property hx)
    exact Subset.antisymm (choices_subset g hj hu' h) (choices_subset g hj hu h)
  let e : Choice m H (labels H U j) T ≃ Choice m H (labels H U' j) T :=
    Equiv.piCongrRight fun Y => Equiv.subtypeEquiv (Equiv.refl _) (fun D => by rw [he]; rfl)
  exact Fintype.sum_equiv e _ _ fun _ => rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Translation.Packet
end
