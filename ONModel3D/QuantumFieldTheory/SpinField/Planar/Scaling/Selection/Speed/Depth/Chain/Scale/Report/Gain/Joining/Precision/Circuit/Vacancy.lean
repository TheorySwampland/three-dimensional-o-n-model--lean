module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Raw
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Raise.Index

/-! Separate genuine records from vacant parent corrections using the actual selected representatives. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit

open Finset Network Network.Flow Acceleration
open Acceleration.Support (Fiber Space)
open Acceleration.Cluster (Scheme)
open Acceleration.Register (Geometry Packet size)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Letter.Period.Magnetic (N)
open scoped Classical
variable {κ : Type} {F : Frame κ} {u r H δ q K : ℝ}
    {a m : ℕ} {X Y Z : Finset Site} {D S V : Finset (Finset Site)}
    (g : Scheme F u r H δ m a) (η : Wide)

open Turn
open Draw (Mark output)
open Register (support width_real)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Slot (Mass)
open Raise (shrinkCost Covered Record)
open scoped Classical
variable {B M : Finset Site} {w : Mark D}
open Lift (marker marked_only)
open Raise (marked)

def Vacancy (m : ℕ) (M : Finset Site) (w : Mark D) (V : Finset (Finset Site)) :=
  V ⊆ D ∧ D \ V ⊆ M.image (marker m) ∧
    Disjoint (Register.output m (D \ V)) (V.biUnion (Draw.title m w))

theorem kept (m : ℕ) (M : Finset Site) (w : Mark D) : Vacancy m M w D := by
  simp [Vacancy,Register.output]

theorem singleton_title {y : Site} (hh : marker m y ∈ D) (w : Mark D) :
    Draw.title m w (marker m y) = Register.title m (marker m y) := by
  rw [marker,Draw.title_singleton m w hh,Register.title_singleton]

def missing (m : ℕ) (w : Mark D) (V : Finset (Finset Site)) :=
  marked (output m w) (Register.output m (D \ V))

variable (hv : Vacancy m M w V)
include hv

theorem Vacancy.inside : Register.output m (D \ V) ⊆ output m w := by
  intro y hy
  obtain ⟨X,hX,hy⟩ := Register.mem_output.mp hy
  obtain ⟨x,_,rfl⟩ := mem_image.mp (hv.2.1 hX)
  refine Draw.mem_output.mpr ⟨_,(mem_sdiff.mp hX).1,?_⟩
  rwa [singleton_title (mem_sdiff.mp hX).1 w]

theorem Vacancy.card : (missing m w V).card = (D \ V).card := by
  rw [missing,Raise.marked_card hv.inside]
  exact (card_image_of_injective _ (Lift.marker_injective m)).symm.trans
    (congrArg Finset.card (marked_only hv.2.1).2)

theorem Vacancy.nonempty (hne : V ≠ D) : (missing m w V).Nonempty := by
  rw [← card_pos,hv.card,card_sdiff_of_subset hv.1]
  exact Nat.sub_pos_of_lt (card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨hv.1,hne⟩))

theorem Vacancy.excess : size V - V.card = size D - D.card := by
  have hh : size (D \ V) = (D \ V).card := by
    have h1 : ∀ X ∈ D \ V, X.card = 1 := by
      intro X hX
      obtain ⟨y,_,rfl⟩ := mem_image.mp (hv.2.1 hX)
      exact card_singleton _
    rw [Register.size,sum_congr rfl h1,sum_const,smul_eq_mul,mul_one]
  have hc := card_sdiff_add_card_eq_card hv.1
  have hs : size (D \ V) + size V = size D := sum_sdiff hv.1
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit
end
