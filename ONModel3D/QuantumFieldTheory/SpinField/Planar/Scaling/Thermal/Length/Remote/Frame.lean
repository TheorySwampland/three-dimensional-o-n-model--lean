module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Translate

/-! A common description of physical coordinates for the two
target graphs. A change of center inside the same window keeps
the field outside and preserves the permitted physical jumps. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote

open StatisticalMechanics.PhaseDiagram Critical
open Arrival (cube place)
open Current.Twist.Row.Jump (tile mean)

variable {I E : Type} [Fintype E] [DecidableEq I] {N u t : ℕ}

/-- Every nonsingleton fibre lies in one box separated from the
whole window along some coordinate axis, on either side. -/
def Located (π : ↥(box N) → I) (w : Site) (u : ℕ) : Prop :=
  ∀ i, (Finset.univ.filter fun x => π x = i).Nontrivial →
    ∃ c : Site, ∃ r : ℕ, 1 ≤ r ∧ (∀ x, π x = i → x.val-c ∈ box r) ∧
      ∃ j : Fin 3, (30:ℤ)*r+u ≤ |c j-w j|

structure Frame (G : NonGaussian.Bridge.Graph I E) (π : ↥(box N) → I)
    (S : Finset I) (p : I → Site) (w : Site) (u : ℕ) : Prop where
  position : ∀ x, cube w u x → p (π x) = x.val - w
  preimage : ∀ x, p (π x) ∈ box u → p (π x) = x.val - w
  recover : ∀ i, p i ∈ box u → π (place N w (p i)) = i
  apart : ∀ i ∈ S, p i ∉ box u
  jump : ∀ i j, G.jump i j ≠ 0 → p j ∈ box u → ‖p i - p j‖ = 1
  located : Located π w u

variable {G : NonGaussian.Bridge.Graph I E} {π : ↥(box N) → I}
    {S : Finset I} {p : I → Site} {w z : Site}

theorem Located.injective (hπ : Function.Injective π) : Located π w u := by
  intro i hi
  obtain ⟨x,hx,y,hy,hxy⟩ := hi
  exact (hxy (hπ ((Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm))).elim

theorem Located.shift (h : Located π w u) (hz : ‖z‖ + t ≤ (u:ℝ)) :
    Located π (w+z) t := by
  intro i hi
  obtain ⟨c,r,hr,hc,j,hj⟩ := h i hi
  refine ⟨c,r,hr,hc,j,?_⟩
  have hu : |z j| + (t:ℤ) ≤ u := by
    have hh := (add_le_add (norm_le_pi_norm z j) (le_refl (t:ℝ))).trans hz
    rw [Int.norm_eq_abs] at hh
    exact_mod_cast hh
  have hd : |c j-w j| ≤ |c j-(w+z) j| + |z j| := by
    refine le_trans ?_ (abs_add_le _ _)
    rw [Pi.add_apply, ← sub_sub, sub_add_cancel]
  omega

theorem Located.restrict (h : Located π w u) (ht : t ≤ u) : Located π w t := by
  intro i hi
  obtain ⟨c,r,hr,hc,j,hj⟩ := h i hi
  exact ⟨c,r,hr,hc,j,by omega⟩

theorem Frame.shift (h : Frame G π S p w u) (hz : ‖z‖ + t ≤ (u:ℝ)) :
    Frame G π S (fun x => p x-z) (w+z) t := by
  have up (i : I) (hi : p i-z ∈ box t) : p i ∈ box u :=
    mem_box_norm.mpr ((norm_le_norm_sub_add (p i) z).trans
      ((add_le_add (mem_box_norm.mp hi) le_rfl).trans (by rwa [add_comm])))
  refine ⟨fun x hx => ?_,fun x hx => ?_,fun i hi => ?_,fun i hi h' => h.apart i hi (up i h'),
    ?_,h.located.shift hz⟩
  · rw [h.position x (Linear.cube_shift hz hx),sub_sub]
  · rw [h.preimage x (up _ hx),sub_sub]
  · have he : place N (w+z) (p i-z) = place N w (p i) := by
      simp only [place,show w+z+(p i-z) = w+p i by abel]
    rw [he]
    exact h.recover i (up i hi)
  · intro i j he hj
    rw [sub_sub_sub_cancel_right]
    exact h.jump _ _ he (up j hj)

theorem Frame.restrict (h : Frame G π S p w u) (ht : t ≤ u) :
    Frame G π S p w t :=
  ⟨fun x hx => h.position x (Cut.box_subset ht hx),
    fun x hx => h.preimage x (Cut.box_subset ht hx),
    fun i hi => h.recover i (Cut.box_subset ht hi),
    fun i hi hm => h.apart i hi (Cut.box_subset ht hm),
    fun i j he hj => h.jump i j he (Cut.box_subset ht hj),
    h.located.restrict ht⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote
