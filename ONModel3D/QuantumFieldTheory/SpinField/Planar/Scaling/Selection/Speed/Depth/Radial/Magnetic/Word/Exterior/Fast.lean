module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Density.Moment

/-! Rapid scalar decay is stable under a moving lower limit in
a telescoping sum. No constants depend on the length of the interval
of summation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior

open Meet.Reading.Orbit renaming weight → stageWeight
open Magnetic.Word.Density (weight_nonneg weight_mul)
open Filter Finset
open scoped Classical Topology

variable {f g : ℕ → ℝ}

def Fast (f : ℕ → ℝ) := ∀ k : ℕ, ∀ᶠ n in atTop, stageWeight k n * |f n| ≤ 1

namespace Fast

theorem of_bound (h : ∀ k : ℕ, ∃ C : ℝ, ∀ᶠ n in atTop, stageWeight k n * |f n| ≤ C) :
    Fast f := by
  intro k
  obtain ⟨C,hC⟩ := h (k+1)
  filter_upwards [hC,tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop C)] with n hn hn'
  rw [weight_mul,show stageWeight 1 n = (n+1:ℝ) by simp [stageWeight],mul_comm (stageWeight k n),mul_assoc] at hn
  apply le_of_mul_le_mul_left _ (show (0:ℝ)<n+1 by positivity)
  rw [mul_one]
  exact hn.trans (hn'.trans (le_add_of_nonneg_right zero_le_one))

theorem mono (hf : Fast f) (h : ∀ᶠ n in atTop, |g n| ≤ |f n|) : Fast g := by
  intro k
  filter_upwards [h,hf k] with n hn hj
  exact (mul_le_mul_of_nonneg_left hn (weight_nonneg ..)).trans hj

theorem add (hf : Fast f) (hg : Fast g) : Fast (fun n => f n + g n) := by
  apply of_bound
  intro k
  refine ⟨1+1,?_⟩
  filter_upwards [hf k,hg k] with n hn hm
  refine (mul_le_mul_of_nonneg_left (abs_add_le ..) (weight_nonneg ..)).trans ?_
  rw [mul_add]
  exact add_le_add hn hm

theorem scale (hf : Fast f) (c : ℝ) : Fast (fun n => c * f n) := by
  apply of_bound
  intro k
  refine ⟨|c|,?_⟩
  filter_upwards [hf k] with n hn
  rw [abs_mul,mul_left_comm]
  exact mul_le_of_le_one_right (abs_nonneg _) hn

theorem sum {ι : Type*} {s : Finset ι} {F : ι → ℕ → ℝ} (h : ∀ i ∈ s, Fast (F i)) :
    Fast (fun n => ∑ i ∈ s, F i n) := by
  induction s using Finset.induction_on with
  | empty => intro k; simp
  | @insert i s hi ih =>
    simp only [sum_insert hi]
    exact (h i (mem_insert_self ..)).add (ih fun j hj => h j (mem_insert_of_mem hj))

theorem uniform {F : ℕ → ℕ → ℝ} (h : ∀ u : ℕ → ℕ, (∀ n, u n ≤ n) →
    Fast (fun n => F (u n) n)) (k : ℕ) :
    ∀ᶠ n in atTop, ∀ D ≤ n, stageWeight k n * |F D n| ≤ 1 := by
  let u := fun n => if ht : ∃ D ≤ n, ¬ stageWeight k n * |F D n| ≤ 1 then ht.choose else 0
  have hu (n) : u n ≤ n := by
    unfold u
    split
    · exact (Exists.choose_spec ‹∃ D ≤ n, _›).1
    exact Nat.zero_le _
  filter_upwards [h u hu k] with n hn D hD
  by_contra ht
  have he : ∃ D ≤ n, ¬ stageWeight k n * |F D n| ≤ 1 := ⟨D,hD,ht⟩
  rw [show u n = he.choose from dite_eq_left he] at hn
  exact he.choose_spec.2 hn

theorem telescope {F : ℕ → ℕ → ℝ} (ht : ∀ D, Tendsto (F D) atTop (𝓝 (f D)))
    (h : ∀ u : ℕ → ℕ, (∀ n, u n ≤ n) → Fast (fun n => F (u n) (n+1) - F (u n) n)) :
    Fast (fun D => f D - F D D) := by
  refine of_bound fun k => ⟨Density.series,?_⟩
  have hs := uniform (F := fun D n => F D (n+1) - F D n) h (k+2)
  obtain ⟨j,hj⟩ := eventually_atTop.mp hs
  filter_upwards [eventually_ge_atTop j] with D hD
  refine le_of_tendsto (((ht D).sub_const (F D D)).abs.const_mul (stageWeight k D)) ?_
  filter_upwards [eventually_ge_atTop D] with N hN
  rw [← sum_Ico_sub (F D) hN]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs ..) (weight_nonneg ..)).trans ?_
  rw [mul_sum]
  refine (sum_le_sum fun n hn => ?_).trans
    (Density.finite.sum_le_tsum (Ico D N) (fun _ _ => by positivity))
  have hd := (mem_Ico.mp hn).1
  have he := hj n (hD.trans hd) D hd
  rw [weight_mul,mul_right_comm,show stageWeight 2 n = (n+1:ℝ)^2 from rfl] at he
  rw [le_div_iff₀ (by positivity)]
  refine le_trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (abs_nonneg _)) (by positivity)) he
  exact pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hd) le_rfl) _

end Fast

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Exterior
end
