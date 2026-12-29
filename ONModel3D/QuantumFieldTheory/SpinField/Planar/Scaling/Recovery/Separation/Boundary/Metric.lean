module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Separation.Boundary.Shape
public import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Tactic.Linarith

/-! In the coordinate maximum metric, the symmetric band is precisely the
open thickening of the boundary of a nondegenerate rectangle. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary

open QFTInfra.Foundation
open Block.Placement (inside outside)

variable {u v : Point 2} {d : ℝ}

theorem closure_inside (hw : ∀ j, u j < v j) :
    closure (inside u v) = {x | ∀ j, u j ≤ x j ∧ x j ≤ v j} := by
  have he : inside u v = Set.univ.pi (fun j => Set.Ioo (u j) (v j)) := by
    ext x
    rw [Set.mem_univ_pi]
    rfl
  rw [he, closure_pi_set]
  ext x
  simp only [Set.mem_univ_pi, closure_Ioo (hw _).ne, Set.mem_Icc, Set.mem_ofPred_eq]

theorem compl_closure_inside (hw : ∀ j, u j < v j) :
    (closure (inside u v))ᶜ = outside u v := by
  rw [closure_inside hw]
  ext x
  change (¬∀ j, u j ≤ x j ∧ x j ≤ v j) ↔ ∃ j, x j < u j ∨ v j < x j
  simp only [not_forall, not_and_or, not_le]

private theorem near_interval {a b x : ℝ} (hab : a < b) (hl : a + -d < x)
    (hr : x < b - -d) (hd : 0 < d) :
    ∃ y, (a ≤ y ∧ y ≤ b) ∧ dist x y < d := by
  simp only [Real.dist_eq, abs_lt]
  rcases lt_or_ge x a with h|h
  · exact ⟨a, ⟨le_rfl,hab.le⟩, by linarith only [hl], by linarith only [h,hd]⟩
  rcases lt_or_ge b x with k|k
  · exact ⟨b, ⟨hab.le,le_rfl⟩, by linarith only [k,hd], by linarith only [hr]⟩
  exact ⟨x, ⟨h,k⟩, by simp [hd]⟩

theorem band_eq_thickening (hw : ∀ j, u j < v j) (hd : 0 < d) :
    band u v d d = Metric.thickening d (frontier (inside u v)) := by
  have ho : IsOpen (inside u v) := insideAt_zero u v ▸ insideAt_open u v 0
  rw [frontier, ho.interior_eq, closure_inside hw]
  ext x
  rw [Metric.mem_thickening_iff]
  constructor
  · rintro ⟨hx, j, hj⟩
    -- Clamp all other coordinates independently and move j onto the chosen face.
    have hface : ∃ y, (u j ≤ y ∧ y ≤ v j) ∧ dist (x j) y < d ∧
        ¬(u j < y ∧ y < v j) := by
      have hl := (hx j).1
      have hr := (hx j).2
      simp only [Real.dist_eq, abs_lt]
      rcases hj with h|h
      · exact ⟨u j, ⟨le_rfl,(hw j).le⟩,
          ⟨by linarith only [hl], by linarith only [h]⟩, fun a => lt_irrefl _ a.1⟩
      exact ⟨v j, ⟨(hw j).le,le_rfl⟩,
        ⟨by linarith only [h], by linarith only [hr]⟩, fun a => lt_irrefl _ a.2⟩
    obtain ⟨a,ha,hda,hna⟩ := hface
    choose y hy hy' using fun i => near_interval (hw i) (hx i).1 (hx i).2 hd
    refine ⟨Function.update y j a, ⟨?_,?_⟩, (dist_pi_lt_iff hd).2 ?_⟩
    · intro i
      by_cases hi : i = j
      · simpa [hi] using ha
      simpa [hi] using hy i
    · intro h
      exact hna (by simpa using h j)
    intro i
    by_cases hi : i = j
    · simpa [hi] using hda
    simpa [hi] using hy' i
  rintro ⟨y, ⟨hy,hy'⟩, hdxy⟩
  have hdiff := (dist_pi_lt_iff hd).1 hdxy
  simp only [Real.dist_eq, abs_lt] at hdiff
  constructor
  · intro i
    exact ⟨by linarith only [(hy i).1, (hdiff i).1],
      by linarith only [(hy i).2, (hdiff i).2]⟩
  by_contra h
  apply hy'
  intro i
  have hl : u i - -d ≤ x i := le_of_not_gt fun hg => h ⟨i,.inl hg⟩
  have hr : x i ≤ v i + -d := le_of_not_gt fun hg => h ⟨i,.inr hg⟩
  exact ⟨by linarith only [hl,(hdiff i).2], by linarith only [hr,(hdiff i).1]⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Separation.Boundary
