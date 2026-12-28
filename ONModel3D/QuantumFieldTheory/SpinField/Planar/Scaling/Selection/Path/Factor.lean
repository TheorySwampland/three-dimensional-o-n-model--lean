module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Endpoint
import Mathlib.Tactic.Positivity

/-! A correction evaluated at two actual visits. We retain the multiplier
witness because its own change of base enters the translation estimate. -/

@[expose] public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path

open Asymptotics Filter Finset Meet
open scoped Topology

variable {ι E F V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup V] [NormedSpace ℝ V]
    {l : Filter ι} {w w' : ι → ℝ} {y : ι → E} {k N : ℕ}
    {A B : ι → FormalMultilinearSeries ℝ E (F →L[ℝ] V)}
    {f g : ι → FormalMultilinearSeries ℝ E F} {p q : ι → FormalMultilinearSeries ℝ E V}

/-- A specified multiplier in the bounded coefficient ideal. -/
structure Factor (l : Filter ι) (w : ι → ℝ) (p : ι → FormalMultilinearSeries ℝ E V)
    (f : ι → FormalMultilinearSeries ℝ E F)
    (A : ι → FormalMultilinearSeries ℝ E (F →L[ℝ] V)) : Prop where
  bounded : BoundedCoeff l A
  coeff : ∀ i N : ℕ, ∃ C > (0 : ℝ), ∀ᶠ s in l, ∀ x : E,
    ‖p s i (fun _ => x) - productTerm A f s x i‖ ≤ C * w s ^ N * ‖x‖ ^ i

theorem factor_iff : Multiple l w p f ↔ ∃ A, Factor l w p f A := by
  constructor
  · rintro ⟨A, hA, h⟩
    exact ⟨A, hA, h⟩
  rintro ⟨A, h⟩
  exact ⟨A, h.bounded, h.coeff⟩

namespace Factor

theorem enlarge (h : Factor l w p f A) (hw : ∀ᶠ s in l, 0 ≤ w s ∧ w s ≤ w' s) :
    Factor l w' p f A := by
  refine ⟨h.bounded, fun i N => ?_⟩
  obtain ⟨C, hC, he⟩ := h.coeff i N
  refine ⟨C, hC, ?_⟩
  filter_upwards [hw, he] with s hs hs' x
  exact (hs' x).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hs.1 hs.2 N) hC.le) (by positivity))

theorem zero (h : Factor l w p f A) (hw : ∀ᶠ s in l, 0 ≤ w s) (N : ℕ) :
    (fun s => origin (p s) - origin (A s) (origin (f s))) =O[l] fun s => w s ^ N := by
  obtain ⟨C, _, he⟩ := h.coeff 0 N
  refine IsBigO.of_bound C ?_
  filter_upwards [hw, he] with s hs hs'
  rw [Real.norm_of_nonneg (pow_nonneg hs _)]
  simpa only [productTerm, Residue.coeffApply, Nat.zero_add, sum_range_one, Nat.sub_zero, origin, pow_zero,
    mul_one] using hs' 0

theorem evaluate (h : Factor l w p f A) (hf : BoundedCoeff l f)
    (hs : Small l y w) (k N : ℕ) :
    (fun s => jet p k y s - jet A k y s (jet f k y s)) =O[l] error y w k N := by
  have he : (fun s => jet p k y s - ∑ i ∈ range (k+1), productTerm A f s (y s) i)
      =O[l] fun s => w s ^ N := by
    simp only [jet_eq_sum, ← sum_sub_distrib]
    refine IsBigO.fun_sum (A := fun i s => term p i y s - productTerm A f s (y s) i) ?_
    intro i _
    obtain ⟨C, hC, hb⟩ := h.coeff i N
    refine IsBigO.of_bound C ?_
    filter_upwards [hs.unit, hs.nonneg, hb] with s hu hw hb'
    rw [Real.norm_of_nonneg (pow_nonneg hw N)]
    exact (hb' _).trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ (norm_nonneg _) hu))
  have hr := (h.bounded.product hf hs.displacement k).trans (hs.power k N)
  exact ((he.trans (hs.speed_power k N)).sub hr).congr_left fun _ =>
    sub_sub_sub_cancel_right _ _ _

theorem translate (h : Factor l w p f A) (h' : Factor l w q g B) (hf : BoundedCoeff l f)
    (hs : Small l y w)
    (hA : (fun s => jet A k y s - origin (B s)) =O[l] error y w k N)
    (hu : (fun s => jet f k y s - origin (g s)) =O[l] error y w k N) :
    (fun s => jet p k y s - origin (q s)) =O[l] error y w k N := by
  have hB : (fun s => origin (B s)) =O[l] fun _ => (1 : ℝ) := by
    simpa only [pow_zero] using! h'.bounded.term_le 0 (fun _ => (0 : E))
  have h₁ := apply_bound hA (hf.jet_le hs.displacement k)
  have h₂ := apply_bound hB hu
  simp only [mul_one] at h₁
  simp only [one_mul] at h₂
  have h₃ := h.evaluate hf hs k N
  have h₄ := (h'.zero hs.nonneg N).trans (hs.speed_power k N)
  refine (((h₃.add h₁).add h₂).sub h₄).congr_left fun s => ?_
  simp only [sub_apply, map_sub]
  abel

end Factor
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Path
