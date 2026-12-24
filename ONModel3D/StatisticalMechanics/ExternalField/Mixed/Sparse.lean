module

public import ONModel3D.StatisticalMechanics.ExternalField.Mixed.Pair

/-! Partial strengths of windows at sparse positions keep half of the
homogeneous field. At each site at most one window contributes. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed

open MeasureTheory LeeYang

variable {N : ℕ+} {h r : ℝ} {S T : Finset Site} {a e : Fin N} {z l : Profile N}

theorem source_sum (Λ : Finset Site) {ι : Type*} (T : Finset ι) (f g : ι → Profile N) :
    source Λ (∑ y ∈ T, f y) (∑ y ∈ T, g y) = fun η => ∑ y ∈ T, source Λ (f y) (g y) η := by
  classical
  funext η
  induction T using Finset.induction_on with
  | empty => simp [source]
  | @insert y T hy ih => rw [Finset.sum_insert hy, Finset.sum_insert hy, source_add, ih,
      Finset.sum_insert hy]

theorem sum_ge_of_single {ι : Type*} {T : Finset ι} {f : ι → ℝ} {b : ℝ} (hb : 0 ≤ b)
    (hf : ∀ y ∈ T, -b ≤ f y) (hs : ∀ y ∈ T, ∀ y' ∈ T, f y ≠ 0 → f y' ≠ 0 → y = y') :
    -b ≤ ∑ y ∈ T, f y := by
  by_cases h : ∃ y ∈ T, f y ≠ 0
  · obtain ⟨y, hy, hn⟩ := h
    rw [Finset.sum_eq_single_of_mem y hy fun y' hy' hne => by
      by_contra hn'
      exact hne (hs y' hy' y hy hn' hn)]
    exact hf y hy
  · push Not at h
    rw [Finset.sum_eq_zero h]
    exact neg_nonpos.mpr hb

theorem admissible_sparse (hae : a ≠ e) (hr : 0 ≤ r) (hrh : 16 * r ≤ h) (hw : IsWindow a r S z l)
    (hT : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → 2 * spread S < length (x - y)) {θ : Site → ℝ}
    (hθ : ∀ x, θ x ∈ Set.Icc (0:ℝ) 1) :
    Admissible a e (h/2) (axial e h + ∑ y ∈ T, θ y • moved y z) (∑ y ∈ T, θ y • moved y l) := by
  have hv (g : Profile N) (x : Site) (j : Fin N) :
      (∑ y ∈ T, θ y • moved y g) x j = ∑ y ∈ T, θ y * g (x - y) j := by
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, moved]
  refine ⟨fun x => ?_, fun x => ?_, fun x j => ?_, fun x => ?_⟩
  · rw [Pi.add_apply, Pi.add_apply, hv]
    simp [axial, hae, hw.axis_field]
  · rw [hv]
    simp [hw.axis_pin]
  · rw [hv]
    exact Finset.sum_nonneg fun y _ => mul_nonneg (hθ y).1 (hw.pin_mem _ _).1
  · rw [Pi.add_apply, Pi.add_apply, hv, hv, Finset.mul_sum, add_sub_assoc, ← Finset.sum_sub_distrib]
    have hz : axial e h x e = h := by simp [axial]
    have hb := sum_ge_of_single (T := T) (b := 3*r)
      (f := fun y => θ y * z (x-y) e - 2 * (θ y * l (x-y) e)) (by positivity) ?_ ?_
    · rw [hz]
      linarith only [hb, hr, hrh]
    · intro y _
      have h1 := (abs_le.mp (hw.field_le (x-y) e)).1
      have h2 := (hw.pin_mem (x-y) e).2
      have h3 : -(3*r) ≤ z (x-y) e - 2 * l (x-y) e := by linarith only [h1, h2]
      have h4 := mul_le_mul_of_nonneg_left h3 (hθ y).1
      have h5 := mul_le_mul_of_nonneg_right (hθ y).2 (by positivity : 0 ≤ 3*r)
      linarith only [h4, h5]
    · intro y hy y' hy' hn hn'
      have hs {y : Site} (hn : θ y * z (x-y) e - 2 * (θ y * l (x-y) e) ≠ 0) : x - y ∈ S := by
        by_contra hx
        exact hn (by rw [hw.field_support _ hx, hw.pin_support _ hx]; simp)
      by_contra hne
      have h1 := hT y hy y' hy' hne
      have h2 := distance_le (hs hn) (hs hn')
      rw [sub_self, show length 0 = 0 by simp [length], zero_add] at h2
      exact h1.not_ge h2

end QFTModel.ONModel3D.StatisticalMechanics.ExternalField.Mixed
end
