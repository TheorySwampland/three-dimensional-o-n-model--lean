module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate.Change

/-! Seminorm inequalities for the form with a fixed nonnegative pair. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate

open Finset

variable {S : Form} {f g h k u H : Space → ℝ}

theorem square_mono (hS : Positive S) (hh : Window h) (hH : Window H) (lu : ∀ x, |u x| ≤ H x) :
    S u u h h ≤ S H H h h := by
  have pH (x : Space) : 0 ≤ H x := (abs_nonneg _).trans (lu x)
  have h1 := hS.abs_le hh hh hH lu lu
  rw [Real.mul_self_sqrt (hS.nonneg h H H hh hH hH pH pH)] at h1
  rw [hS.pair u u,hS.pair H H]
  exact (le_abs_self _).trans h1

theorem square_scale (hS : Positive S) {M : ℝ} (hh : Window h) (hH : Window H)
    (lu : ∀ x, |u x| ≤ M * H x) : S u u h h ≤ M^2 * S H H h h := by
  have := square_mono hS (H := M • H) hh (hH.smul M) lu
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at this
  exact this.trans_eq (by ring)

theorem sqrt_add (hS : Positive S) (hf : Window f) (hg : Window g) (hh : Window h)
    (hk : Window k) (ph : ∀ x, 0 ≤ h x) (pk : ∀ x, 0 ≤ k x) :
    √(S (f+g) (f+g) h k) ≤ √(S f f h k) + √(S g g h k) := by
  have h1 := (le_abs_self _).trans (hS.cauchy hf hg hh hk ph pk)
  have h2 := Real.sq_sqrt (hS.nonneg f h k hf hh hk ph pk)
  have h3 := Real.sq_sqrt (hS.nonneg g h k hg hh hk ph pk)
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  simp only [map_add,LinearMap.add_apply]
  rw [hS.swap g f]
  nlinarith

theorem window_zero : Window (0 : Space → ℝ) := ⟨0,0,fun x => by simp⟩

theorem window_sum {ι : Type*} (I : Finset ι) {F : ι → Space → ℝ} (hF : ∀ i ∈ I, Window (F i)) :
    Window (∑ i ∈ I, F i) := by
  classical
  induction I using Finset.induction_on with
  | empty => rw [sum_empty]; exact window_zero
  | insert i I hi ih =>
    rw [sum_insert hi]
    exact (hF i (mem_insert_self _ _)).add (ih fun j hj => hF j (mem_insert_of_mem hj))

theorem sqrt_sum (hS : Positive S) {ι : Type*} (I : Finset ι) {F : ι → Space → ℝ}
    (hF : ∀ i ∈ I, Window (F i)) (hh : Window h) (hk : Window k) (ph : ∀ x, 0 ≤ h x)
    (pk : ∀ x, 0 ≤ k x) :
    √(S (∑ i ∈ I, F i) (∑ i ∈ I, F i) h k) ≤ ∑ i ∈ I, √(S (F i) (F i) h k) := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | insert i I hi ih =>
    rw [sum_insert hi,sum_insert hi]
    exact (sqrt_add hS (hF i (mem_insert_self _ _))
      (window_sum I fun j hj => hF j (mem_insert_of_mem hj)) hh hk ph pk).trans
        (add_le_add le_rfl (ih fun j hj => hF j (mem_insert_of_mem hj)))

/-- The Cauchy inequality in the second pair. -/
theorem pair_cauchy (hS : Positive S) (hf : Window f) (hh : Window h) (hk : Window k)
    (pf : ∀ x, 0 ≤ f x) : |S f f h k| ≤ √(S f f h h) * √(S f f k k) := by
  rw [hS.pair f f h k,hS.pair f f h h,hS.pair f f k k]
  exact hS.cauchy hh hk hf hf pf pf

/-- The Cauchy inequality in the second pair for a signed window below a multiple of a
nonnegative one. -/
theorem pair_cauchy_scale (hS : Positive S) {M : ℝ} (hM : 0 ≤ M) (hH : Window H) (hh : Window h)
    (hk : Window k) (lu : ∀ x, |u x| ≤ M * H x) :
    |S u u h k| ≤ M^2 * (√(S H H h h) * √(S H H k k)) := by
  have h1 := hS.abs_le hh hk (hH.smul M) lu lu
  simp only [map_smul,LinearMap.smul_apply,smul_eq_mul] at h1
  rw [← mul_assoc,Real.sqrt_mul (by positivity),Real.sqrt_mul_self hM,← mul_assoc M M,
    Real.sqrt_mul (by positivity),Real.sqrt_mul_self hM] at h1
  rw [hS.pair u u,hS.pair H H h h,hS.pair H H k k]
  exact h1.trans_eq (by ring)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Fourth.Eliminate
end
