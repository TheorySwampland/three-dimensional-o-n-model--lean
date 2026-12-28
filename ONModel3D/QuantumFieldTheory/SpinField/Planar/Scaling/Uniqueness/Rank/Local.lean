module

public import Mathlib.Topology.Baire.LocallyCompactRegular
public import Mathlib.Order.Lattice.Nat

/-! A local rank argument with no comparison of different Hilbert
spaces. No uniform bound on the number of levels is assumed. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank

open Filter Set
open scoped Topology

variable {X : Type*} [TopologicalSpace X] [BaireSpace X]

/-- Two finite ranks which cannot fall under a small perturbation
are simultaneously constant on an open dense set. -/
theorem dense (a b : X → ℕ)
    (ha : ∀ x, ∀ᶠ y in 𝓝 x, a x ≤ a y) (hb : ∀ x, ∀ᶠ y in 𝓝 x, b x ≤ b y) :
    Dense {x | ∀ᶠ y in 𝓝 x, a y = a x ∧ b y = b x} := by
  let r := fun x => a x + b x
  let F := fun n : ℕ => {x | r x ≤ n}
  have hc (n) : IsClosed (F n) := by
    apply isOpen_compl_iff.mp
    refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
    change ¬ a x + b x ≤ n at hx
    filter_upwards [ha x,hb x] with y h₁ h₂
    exact fun hy => hx ((Nat.add_le_add h₁ h₂).trans hy)
  have he : ⋃ n, F n = univ :=
    eq_univ_of_forall fun x => mem_iUnion.mpr ⟨r x,show r x ≤ r x from le_rfl⟩
  rw [dense_iff_inter_open]
  intro U hU hu
  obtain ⟨x,hx,hx'⟩ :=
    (dense_iUnion_interior_of_closed hc he).inter_open_nonempty _ hU hu
  obtain ⟨n,hn⟩ := mem_iUnion.mp hx'
  let V := U ∩ interior (F n)
  have hv : IsOpen V := hU.inter isOpen_interior
  have hbdd : BddAbove (r '' V) := by
    refine ⟨n,?_⟩
    rintro _ ⟨z,hz,rfl⟩
    exact interior_subset hz.2
  obtain ⟨p,hp,hmax⟩ := Nat.sSup_mem (show (r '' V).Nonempty from
    ⟨_,x,⟨hx,hn⟩,rfl⟩) hbdd
  refine ⟨p,hp.1,?_⟩
  filter_upwards [ha p,hb p,hv.mem_nhds hp] with y h₁ h₂ hy
  have h₃ : r y ≤ r p := hmax.symm ▸ le_csSup hbdd (mem_image_of_mem r hy)
  change a y + b y ≤ a p + b p at h₃
  omega

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Uniqueness.Rank
