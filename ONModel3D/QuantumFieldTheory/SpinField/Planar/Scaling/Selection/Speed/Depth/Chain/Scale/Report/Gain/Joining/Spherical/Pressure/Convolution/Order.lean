module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Registration.Pick
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tensor

/-! Permutation-invariant labels retain the native pole of every occurrence and
count multiplicities. A pooled family has the sum of the individual counts. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution

open Finset Network Network.Flow
open Mixed (Graph)
open Spherical.Projection.Registration
open Letter.Period.Magnetic (N)
open Letter.Period.Magnetic.Initial (Tested)
open scoped Classical

variable {κ : Type} {F : Frame κ} {M : Model F} {s : ℝ}

def entry (g : Graph) (i : Fin g.word.1) := (g.word.2 i,g.pole i)

def inventory (g : Graph) : Item × Atlas.Space → ℕ :=
  fun x => ∑ i : Fin g.word.1, if entry g i = x then 1 else 0

theorem inventory_card (g : Graph) (x : Item × Atlas.Space) :
    inventory g x = Fintype.card {i // entry g i = x} := by
  rw [Fintype.card_subtype,card_filter,inventory]
  refine sum_congr rfl fun i _ => ?_
  by_cases h : entry g i = x
  · simp only [ite_eq_left h]
  simp only [ite_eq_right h]

theorem reorder_of_inventory {g f : Graph} (h : inventory g = inventory f) :
    ∃ e : Fin g.word.1 ≃ Fin f.word.1, ∀ i, entry g i = entry f (e i) := by
  have hc (x : Item × Atlas.Space) :
      Fintype.card {i // entry g i = x} = Fintype.card {i // entry f i = x} := by
    rw [← inventory_card,← inventory_card,h]
  let e (x : Item × Atlas.Space) := Fintype.equivOfCardEq (hc x)
  exact ⟨Equiv.ofFiberEquiv e,fun i => (Equiv.ofFiberEquiv_map e i).symm⟩

theorem inventory_pool {J : Type} [Fintype J] (g : J → Graph) :
    inventory (pool g) = ∑ j, inventory (g j) := by
  funext x
  rw [Finset.sum_apply,inventory,← Equiv.sum_comp (position g),Fintype.sum_sigma]
  refine sum_congr rfl fun j _ => ?_
  unfold inventory
  refine sum_congr rfl fun i _ => ?_
  have he : entry (pool g) (position g ⟨j,i⟩) = entry (g j) i :=
    Prod.ext (pool_item g j i) (pool_pole g j i)
  by_cases h : entry (g j) i = x
  · rw [ite_eq_left (he.trans h),ite_eq_left h]
  rw [ite_eq_right (fun h' => h (he.symm.trans h')),ite_eq_right h]

theorem inventory_union (g f : Graph) :
    inventory (Patch.union g f) = inventory g + inventory f := by
  rw [Patch.union,inventory_pool,Fintype.sum_bool]
  exact add_comm _ _

theorem inventory_vacuum : inventory vacuum = 0 := by
  funext x
  change (∑ i : Fin 0, if entry vacuum i = x then 1 else 0) = (0:ℕ)
  exact sum_of_isEmpty _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Convolution
end
