module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic

/-! Cubic tori of arbitrary even side at least four, as in
continuity/endpoint.md, lines 5–12 and continuity/boundary.md, lines 27–29. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold

open Filter

abbrev Side := {L : ℕ // Even L ∧ 4 ≤ L}

instance sideNeZero (L : Side) : NeZero L.val :=
  ⟨((show 0 < 4 by decide).trans_le L.property.2).ne'⟩

abbrev Cube (L : Side) := Fin 3 → ZMod L.val

def project (L : Side) : Site →+ Cube L where
  toFun x i := (x i : ZMod L.val)
  map_zero' := by ext; simp
  map_add' := by intro x y; ext; simp

theorem project_step (L : Side) (i : Fin 3) :
    project L (Pi.single i 1) = Pi.single i 1 := by
  funext j
  by_cases hi : j = i <;> simp [project, hi]

theorem project_surjective (L : Side) : Function.Surjective (project L) := by
  intro x
  exact ⟨fun i => ZMod.cast (x i), funext fun i => ZMod.intCast_zmod_cast (x i)⟩

theorem eventually_injective {ι : Type*} {l : Filter ι} {a : ι → Side}
    (ha : Tendsto (fun i => (a i).val) l atTop) (S : Finset Site) :
    ∀ᶠ i in l, Set.InjOn (project (a i)) (S : Set Site) := by
  have hb : ∀ᶠ i in l, ∀ x ∈ S, ∀ y ∈ S, ∀ j : Fin 3, (y j - x j).natAbs < (a i).val := by
    refine (eventually_all_finset _).mpr fun x _ => (eventually_all_finset _).mpr fun y _ =>
      eventually_all.mpr fun j => ha.eventually (eventually_gt_atTop (y j - x j).natAbs)
  filter_upwards [hb] with i hi x hx y hy he
  funext j
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub (x j) (y j) (a i).val).mp (congrFun he j)
  exact (sub_eq_zero.mp (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs hd
    (by simpa using hi x hx y hy j))).symm

theorem step_ne_zero (L : Side) (i : Fin 3) : project L (Pi.single i 1) ≠ 0 := by
  let : Fact (1 < L.val) := ⟨(show 1 < 4 by decide).trans_le L.property.2⟩
  rw [project_step]
  intro h
  apply one_ne_zero (α := ZMod L.val)
  simpa only [Pi.single_eq_same, Pi.zero_apply] using congrFun h i

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Threshold
