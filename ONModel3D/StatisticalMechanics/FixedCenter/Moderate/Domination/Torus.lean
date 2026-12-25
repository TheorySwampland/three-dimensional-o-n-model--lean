module

public import ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination.Mirror
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Dyadic
public import ONModel3D.StatisticalMechanics.FixedCenter.Large.Definition
public import NonzeroQFT.TorusLowTemperatureDyadic

/-! The reflections of a dyadic torus. For every edge there is a mirror through its
midpoint, section 2 of research/critical-state/work/moderate.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination

open PhaseDiagram StatMech.FrontierA

variable {k : ℕ}

/-- The ends of the edges of the torus. -/
def ends (k : ℕ) (d : (DyadicTorus k × Fin 3) × Bool) : DyadicTorus k :=
  if d.2 then Large.target (dyadicProjection k) d.1 else d.1.1

theorem target_eq (e : DyadicTorus k × Fin 3) :
    Large.target (dyadicProjection k) e = e.1 + isingTorusStep e.2 := by
  rw [Large.target, dyadicProjection_step]
  rfl

@[simp] theorem ends_false (e : DyadicTorus k × Fin 3) : ends k (e, false) = e.1 := rfl

@[simp] theorem ends_true (e : DyadicTorus k × Fin 3) :
    ends k (e, true) = e.1 + isingTorusStep e.2 := target_eq e

/-- The reflection of the coordinate `j` in the plane before the site `a`. -/
def reflect (j : Fin 3) (a x : DyadicTorus k) : DyadicTorus k :=
  isingTorusReflectSite j (x - a) + a

theorem reflect_reflect (j : Fin 3) (a x : DyadicTorus k) : reflect j a (reflect j a x) = x := by
  simp [reflect]

theorem reflect_step (j : Fin 3) (a x : DyadicTorus k) :
    reflect j a (x + isingTorusStep j) + isingTorusStep j = reflect j a x := by
  rw [reflect, add_sub_right_comm, isingTorusReflectSite_add_step_same, reflect]
  abel

theorem reflect_step_of_ne {i j : Fin 3} (h : i ≠ j) (a x : DyadicTorus k) :
    reflect j a (x + isingTorusStep i) = reflect j a x + isingTorusStep i := by
  rw [reflect, add_sub_right_comm, isingTorusReflectSite_add_step_of_ne j i h, reflect]
  abel

def reflectEdge (j : Fin 3) (a : DyadicTorus k) (e : DyadicTorus k × Fin 3) :
    DyadicTorus k × Fin 3 :=
  (if e.2 = j then reflect j a (e.1 + isingTorusStep e.2) else reflect j a e.1, e.2)

theorem reflectEdge_reflectEdge (j : Fin 3) (a : DyadicTorus k) (e : DyadicTorus k × Fin 3) :
    reflectEdge j a (reflectEdge j a e) = e := by
  obtain ⟨x, i⟩ := e
  by_cases h : i = j
  · subst h
    simp only [reflectEdge, ite_true, reflect_step, reflect_reflect]
  · simp only [reflectEdge, h, ite_false, reflect_reflect]

theorem reflect_of_cross (j i : Fin 3) (a x : DyadicTorus k)
    (h : ¬ (isingTorusInLowerHalf j (x - a) ↔
      isingTorusInLowerHalf j (x + isingTorusStep i - a))) :
    i = j ∧ reflect j a (x + isingTorusStep i) = x := by
  have hij : i = j := by
    by_contra hij
    apply h
    unfold isingTorusInLowerHalf
    rw [add_sub_right_comm, Pi.add_apply, isingTorusStep_apply_of_ne i j (Ne.symm hij), add_zero]
  subst hij
  refine ⟨rfl, ?_⟩
  obtain ⟨h1, h2⟩ := isingTorus_crossing_reflects_endpoints i i (x - a)
  rw [add_sub_right_comm] at h
  by_cases h0 : isingTorusInLowerHalf i (x - a)
  · rw [reflect, add_sub_right_comm, h1 ⟨h0, fun h' => h ⟨fun _ => h', fun _ => h0⟩⟩,
      sub_add_cancel]
  · have h3 : isingTorusInLowerHalf i (x - a + isingTorusStep i) := by
      by_contra h'
      exact h ⟨fun a => (h0 a).elim, fun a => (h' a).elim⟩
    rw [reflect, add_sub_right_comm, isingTorusReflectSite_add_step_same, h2 ⟨h0, h3⟩,
      add_sub_cancel_right, sub_add_cancel]

/-- The mirror in the plane before the site `a`. -/
def mirror (j : Fin 3) (a : DyadicTorus k) : Mirror (ends k) where
  lower x := isingTorusInLowerHalf j (x - a)
  flip := ⟨reflect j a, reflect j a, reflect_reflect j a, reflect_reflect j a⟩
  edge := ⟨reflectEdge j a, reflectEdge j a, reflectEdge_reflectEdge j a,
    reflectEdge_reflectEdge j a⟩
  turn e := decide (e.2 = j)
  flip_flip := reflect_reflect j a
  edge_edge := reflectEdge_reflectEdge j a
  turn_edge _ := rfl
  site_edge := by
    rintro ⟨x, i⟩ b
    change ends k (reflectEdge j a (x, i), _) = reflect j a (ends k ((x, i), b))
    by_cases h : i = j
    · subst h
      cases b
      · simpa [reflectEdge] using reflect_step i a x
      · simp [reflectEdge]
    · cases b
      · simp [reflectEdge, h]
      · simp [reflectEdge, h, reflect_step_of_ne h]
  lower_flip x := by
    change isingTorusInLowerHalf j (reflect j a x - a) ↔ _
    rw [reflect, add_sub_cancel_right, isingTorusReflectSite_not_lower_iff]
  cross := by
    rintro ⟨x, i⟩ h
    rw [ends_true, ends_false] at h
    obtain ⟨h1, h2⟩ := reflect_of_cross j i a x h
    refine ⟨?_, decide_eq_true h1⟩
    change reflectEdge j a (x, i) = (x, i)
    simp only [reflectEdge, h1, ite_true, Prod.mk.injEq, and_true]
    rw [← h1] at h2 ⊢
    exact h2

theorem exists_mirror (e : DyadicTorus k × Fin 3) : ∃ M : Mirror (ends k),
    ¬ (M.lower (ends k (e, false)) ↔ M.lower (ends k (e, true))) := by
  obtain ⟨x, i⟩ := e
  refine ⟨mirror i (x + isingTorusStep i), ?_⟩
  change ¬ (isingTorusInLowerHalf i (ends k ((x, i), false) - (x + isingTorusStep i)) ↔
    isingTorusInLowerHalf i (ends k ((x, i), true) - (x + isingTorusStep i)))
  rw [ends_true, ends_false, sub_self]
  have h0 : isingTorusInLowerHalf i (0 : DyadicTorus k) := by
    unfold isingTorusInLowerHalf
    simp
  have h1 : isingTorusReflectSite i (0 : DyadicTorus k) = x - (x + isingTorusStep i) := by
    funext l
    by_cases hl : l = i
    · subst hl
      simp [isingTorusReflectCoord_eq_neg_sub_one, isingTorusStep_apply_same]
    · simp [isingTorusReflectSite_apply_of_ne i l hl, isingTorusStep_apply_of_ne i l hl]
  rw [← h1, isingTorusReflectSite_not_lower_iff]
  tauto

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Moderate.Domination
end
