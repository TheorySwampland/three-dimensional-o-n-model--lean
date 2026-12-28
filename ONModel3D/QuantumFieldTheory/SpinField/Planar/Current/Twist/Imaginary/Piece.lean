module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary.Flow

/-! Raise the upper truncation of the phase one interval at a time.
The maximal-phase estimate applies at every moving source. This
turns a single comparison of one-point functions into a finite-graph
inequality for an arbitrary phase profile. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary

open StatisticalMechanics Susceptibility.Average Set

variable {V E : Type} [Fintype V] [Fintype E] (R : Rotor V E) (φ : V → ℝ)

def residual (φ : V → ℝ) : ℝ := Real.log (Z R φ 1) - cost R φ

theorem residual_le {ψ : ℝ → V → ℝ} {d : V → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hψ : ∀ t : ℝ, ∀ x, HasDerivAt (fun s => ψ s x) (d x) t)
    (hd : ∀ x, 0 ≤ d x) (hmax : ∀ t ∈ Icc a b, ∀ x, 0 < d x → ∀ y, ψ t y ≤ ψ t x) :
    residual R (ψ b) ≤ residual R (ψ a) := by
  classical
  let F := fun t => residual R (ψ t)
  have h (t : ℝ) : HasDerivAt F
      ((∑ x, d x * (R.f x / 2 * signal R (ψ t) (ψ t x) x 1)) / Z R (ψ t) 1 -
        slope R (ψ t) d) t :=
    ((deriv_Z R (hψ t)).log (Z_pos _ _ _).ne').fun_sub (deriv_cost R (hψ t))
  have hm : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun t _ => (h t).continuousAt.continuousWithinAt)
      (fun t _ => (h t).differentiableAt.differentiableWithinAt)
    intro t ht
    rw [(h t).deriv,sub_nonpos]
    exact log_slope R _ _ hd (hmax t (interior_subset ht))
  exact hm (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab

def clip (t : ℝ) (x : V) : ℝ := min (φ x) t

theorem clip_gap {a b : ℝ} (hab : a ≤ b) (hg : ∀ x, φ x ∉ Ioo a b) :
    residual R (clip φ b) ≤ residual R (clip φ a) := by
  let ψ := fun t : ℝ => fun x => if φ x ≤ a then φ x else t
  let d := fun x => if φ x ≤ a then (0 : ℝ) else 1
  have hl : clip φ a = ψ a := by funext x; simp only [ψ,clip,min_def]
  have hu : clip φ b = ψ b := by
    funext x
    by_cases h : φ x ≤ a
    · exact (min_eq_left (h.trans hab)).trans (ite_eq_left h).symm
    · have hb : b ≤ φ x := le_of_not_gt fun hx => hg x ⟨not_le.mp h,hx⟩
      exact (min_eq_right hb).trans (ite_eq_right h).symm
  rw [hl,hu]
  refine residual_le R (d := d) hab ?_ (fun x => ite_nonneg le_rfl zero_le_one) ?_
  · intro t x
    by_cases hx : φ x ≤ a
    · simp only [ψ,d,ite_eq_left hx]
      exact hasDerivAt_const _ _
    · simp only [ψ,d,ite_eq_right hx]
      exact hasDerivAt_id' t
  · intro t ht x hx y
    have hh : ¬ φ x ≤ a := fun h => by simp [d,h] at hx
    simp only [ψ,ite_eq_right hh]
    split
    · rename_i hy
      exact hy.trans ht.1
    · exact le_rfl

theorem clip_le (s : Finset ℝ) {a b : ℝ} (hab : a ≤ b)
    (hs : ∀ x, φ x ∈ Ioo a b → φ x ∈ s) :
    residual R (clip φ b) ≤ residual R (clip φ a) := by
  induction s using Finset.induction_on generalizing a b with
  | empty => exact clip_gap R φ hab fun x hx => Finset.notMem_empty _ (hs x hx)
  | @insert u s _ ih =>
    by_cases hu : u ∈ Ioo a b
    · refine (ih hu.2.le (fun x hx => ?_)).trans (ih hu.1.le (fun x hx => ?_))
      · exact (Finset.mem_insert.mp (hs x ⟨hu.1.trans hx.1,hx.2⟩)).resolve_left hx.1.ne'
      · exact (Finset.mem_insert.mp (hs x ⟨hx.1,hx.2.trans hu.2⟩)).resolve_left hx.2.ne
    · exact ih hab fun x hx =>
        (Finset.mem_insert.mp (hs x hx)).resolve_left (fun h => hu (h ▸ hx))

/-- Compare with an arbitrary constant phase below all given phases. -/
theorem log_source_le {a : ℝ} (ha : ∀ x, a ≤ φ x) :
    Real.log (Z R φ 1) - Real.log (Z R (fun _ => a) 1) ≤ cost R φ := by
  obtain ⟨b,hb⟩ := (Set.finite_range φ).bddAbove
  have h := clip_le R φ (Finset.univ.image φ) (show a ≤ max a b from le_max_left ..)
    (fun x _ => Finset.mem_image_of_mem _ (Finset.mem_univ x))
  have hl : clip φ a = fun _ => a := funext fun x => min_eq_right (ha x)
  have hu : clip φ (max a b) = φ :=
    funext fun x => min_eq_left ((hb ⟨x,rfl⟩).trans (le_max_right ..))
  have hc : cost R (fun _ => a) = 0 := by simp [cost]
  rw [hl,hu,residual,residual,hc] at h
  linarith only [h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Imaginary
end
