module

public import ONModel3D.StatisticalMechanics.Cylinder.Restriction.Invariant
import Mathlib.Tactic

/-! A maximal cyclic subspace contains the entire restricted type.
Adding an orthogonal vector to a generator cannot discard the old
generator, since the two cyclic projections commute. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction

open scoped InnerProductSpace

variable {N d : ℕ+} {R : Action N d}
  {A B C D : Module.End ℂ (Carrier d)}
variable {S : Submodule ℂ (Carrier d)} {x : Carrier d}

def orbit (R : Action N d) (x : Carrier d) :=
  Submodule.span ℂ (Set.range fun g : H N => R g.val x)

theorem mem_orbit (R : Action N d) (x : Carrier d) : x ∈ orbit R x := by
  refine Submodule.subset_span ⟨1,?_⟩
  change R 1 x = x
  rw [map_one R]
  rfl

theorem orbit_invariant (R : Action N d) (x : Carrier d) : Invariant R (orbit R x) := by
  intro g v hv
  induction hv using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨u,rfl⟩ := hy
    refine Submodule.subset_span ⟨g*u,?_⟩
    change R (g.val * u.val) x = _
    rw [map_mul R, mul_apply_eq_comp]
  | zero => rw [map_zero]; exact Submodule.zero_mem _
  | add _ _ _ _ h₁ h₂ => rw [map_add]; exact Submodule.add_mem _ h₁ h₂
  | smul c _ _ h => rw [map_smul]; exact Submodule.smul_mem _ c h

theorem orbit_le (hs : Invariant R S) (hx : x ∈ S) : orbit R x ≤ S := by
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨g,rfl⟩
  exact hs g x hx

theorem cyclic (hR : IsType R) : ∃ x, orbit R x = ⊤ := by
  obtain ⟨_,⟨x,rfl⟩,hmax⟩ := WellFoundedGT.exists_maximal inferInstance
    (Set.range (orbit R)) (Set.range_nonempty _)
  refine ⟨x,top_unique fun y _ => ?_⟩
  let S := orbit R x
  let z := x + (y - S.starProjection y)
  have he : S.starProjection z = x :=
    Submodule.eq_starProjection_of_mem_orthogonal' (mem_orbit R x)
      (S.sub_starProjection_mem_orthogonal y) rfl
  have hx : x ∈ orbit R z :=
    he ▸ (orbit_invariant R z).project hR (orbit_invariant R x) (mem_orbit _ _)
  have hz : z ∈ S := hmax ⟨z,rfl⟩ (orbit_le (orbit_invariant R z) hx) (mem_orbit _ _)
  have hw : z - x + S.starProjection y ∈ S :=
    S.add_mem (S.sub_mem hz (mem_orbit _ _)) (by simp)
  rwa [show z - x + S.starProjection y = y from by unfold z; abel] at hw

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Restriction
end
