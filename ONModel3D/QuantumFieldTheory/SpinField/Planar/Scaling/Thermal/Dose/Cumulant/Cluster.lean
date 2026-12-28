module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant.Pack

/-! A simultaneous grouping at all neighbor radii. Minimize the number
of groups subject to the diameter invariant. Two groups that still touch
could be joined without violating the invariant or the cardinality cap. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant

open Finset Forest
open StatisticalMechanics.PhaseDiagram (LatticeBond)

variable {I : Type} [Fintype I] [DecidableEq I]
  {K : ℕ} {R B η : ℝ} {i j l : I}
  {x : I → LatticeBond} {r : I → ℝ} {g : I → I}

def fiber (g : I → I) (l : I) : Finset I := univ.filter (fun i => g i = l)

theorem mem_fiber : i ∈ fiber g l ↔ g i = l := by simp [fiber]

private def merge (g : I → I) (i j k : I) : I :=
  if g k = g i then g j else g k

private theorem fewer (h : g i ≠ g j) :
    (univ.image (merge g i j)).card < (univ.image g).card := by
  refine lt_of_le_of_lt (card_le_card ?_) (card_erase_lt_of_mem (mem_image_of_mem g (mem_univ i)))
  intro k hk
  obtain ⟨u,_,rfl⟩ := mem_image.mp hk
  unfold merge
  split_ifs with he
  · exact mem_erase.mpr ⟨h.symm,mem_image_of_mem _ (mem_univ _)⟩
  · exact mem_erase.mpr ⟨he,mem_image_of_mem _ (mem_univ _)⟩

private theorem merged (g : I → I) (i j : I) :
    fiber (merge g i j) (g j) = fiber g (g i) ∪ fiber g (g j) := by
  ext k
  simp only [mem_fiber,merge,mem_union]
  split_ifs <;> simp_all

private def Admissible (K : ℕ) (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ)
    (g : I → I) : Prop :=
  ∀ l, Packed B η x r (fiber g l) ∧ (fiber g l).card ≤ K

private theorem preserve (hr : Near R K x r) (hB : 1 ≤ B)
    (hη : 0 < η) (ht : (B+2)^(2*K) * η < 1) (hg : Admissible K B η x r g)
    (h : g i ≠ g j) (hh : Touch B η x r (fiber g (g i)) i j) :
    Admissible K B η x r (merge g i j) := by
  intro l
  by_cases hj : l = g j
  · subst l
    rw [merged]
    have hd : Disjoint (fiber g (g i)) (fiber g (g j)) :=
      disjoint_left.mpr fun _ hu hv => h ((mem_fiber.mp hu).symm.trans (mem_fiber.mp hv))
    have hp := (hg (g i)).1.merge (fun i => (hr.1 i).1) hB hη (hg (g j)).1 hd
      (mem_fiber.mpr rfl) (mem_fiber.mpr rfl) hh
    exact ⟨hp,hp.card hr hB hη ht (by
      rw [card_union_of_disjoint hd, two_mul]
      exact Nat.add_le_add (hg _).2 (hg _).2)⟩
  by_cases hi : l = g i
  · subst l
    have he : fiber (merge g i j) (g i) = ∅ := by
      ext k
      simp only [mem_fiber, merge, notMem_empty, iff_false]
      split_ifs <;> first | assumption | exact Ne.symm hj
    simp [he,Packed]
  have he : fiber (merge g i j) l = fiber g l := by
    ext k
    simp only [mem_fiber, merge]
    split_ifs with hk
    · simp [hk,Ne.symm hi,Ne.symm hj]
    · rfl
  rw [he]
  exact hg l

/-- A group has at most K labels, and its distance to all other groups
dominates both its own diameter and every member's neighbor radius. -/
def Separated (K : ℕ) (B η : ℝ) (x : I → LatticeBond) (r : I → ℝ) (g : I → I) : Prop :=
  (∀ l, (fiber g l).card ≤ K) ∧
    ∀ i j, g i ≠ g j → ¬Touch B η x r (fiber g (g i)) i j

theorem group_exists_packed (hr : Near R K x r) (hK : 0 < K) (hB : 1 ≤ B)
    (hη : 0 < η) (ht : (B+2)^(2*K) * η < 1) :
    ∃ g : I → I, Separated K B η x r g ∧ ∀ l, Packed B η x r (fiber g l) := by
  classical
  have hid : Admissible K B η x r id := by
    intro l
    rw [show fiber id l = {l} by ext; simp [mem_fiber]]
    refine ⟨?_,by rw [card_singleton]; exact hK⟩
    intro L hL i hi j hj
    rw [mem_singleton.mp hi,mem_singleton.mp hj,distance,ite_eq_left rfl]
    have hp := (hr.1 l).1.trans_le (hL l (mem_singleton_self _))
    positivity
  let D := univ.filter (Admissible K B η x r)
  obtain ⟨g,hg,hm⟩ := exists_min_image D (fun g => (univ.image g).card)
    ⟨id,mem_filter.mpr ⟨mem_univ _,hid⟩⟩
  have had := (mem_filter.mp hg).2
  refine ⟨g,⟨fun l => (had l).2,fun i j h hh => ?_⟩,fun l => (had l).1⟩
  exact (fewer h).not_ge (hm _ (mem_filter.mpr
    ⟨mem_univ _, preserve hr hB hη ht had h hh⟩))

theorem group_exists (hr : Near R K x r) (hK : 0 < K) (hB : 1 ≤ B)
    (hη : 0 < η) (ht : (B+2)^(2*K) * η < 1) :
    ∃ g : I → I, Separated K B η x r g :=
  (group_exists_packed hr hK hB hη ht).imp fun _ h => h.1

/-- The grouping constants depend on K and on the multiplier required
by the prediction estimate, never on the order or the positions. -/
theorem separated (hK : 0 < K) (hB : 1 ≤ B) :
    ∃ η > (0 : ℝ), ∀ {I : Type} [Fintype I] [DecidableEq I] {R : ℝ}, 0 < R →
      ∀ x : I → LatticeBond, ∃ r : I → ℝ, Near R K x r ∧
        ∃ g : I → I, Separated K B η x r g := by
  have hp : 0 < (B+2)^(2*K) := by positivity
  refine ⟨(1/2) / (B+2)^(2*K),by positivity,?_⟩
  intro J _ _ R hR x
  obtain ⟨r,hr⟩ := near_exists hR hK x
  refine ⟨r,hr,group_exists hr hK hB (by positivity) ?_⟩
  rw [mul_div_cancel₀ _ hp.ne']
  norm_num

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Cumulant
end
