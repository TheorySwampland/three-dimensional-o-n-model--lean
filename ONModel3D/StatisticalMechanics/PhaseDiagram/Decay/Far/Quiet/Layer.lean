module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet.Reply
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet.Tame
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Sum

/-! A potential that varies on the scale `2 ^ n` and vanishes at the origin, cut to the
annuli of the smaller scales `2 ^ l` and to a core around the origin. The defect of an
annulus is paid by the cost of its scale with the factor `4 ^ (l - n)`, and the core has a
small response. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet

open Finset MeasureTheory
open Duration (Window two)
open Infrared (step scalarLaplace scalarLaplace_apply)
open Radial (rad lap)
open Ratio (defect IsSource)
open Ratio.Far (half half_far)
open Triangle (cost Sided laplace_smul)
open Triangle.Sector (piece piece_apply piece_support)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}
  {B : ℝ} {n l T : ℕ} {u : Site → ℝ}

/-- The product of a window and a function. -/
def times (f : Window) (u : Site → ℝ) : Window :=
  Finsupp.onFinset f.support (fun x => f x * u x) fun _ hx =>
    Finsupp.mem_support_iff.mpr (left_ne_zero_of_mul hx)

theorem times_apply (f : Window) (u : Site → ℝ) (x : Site) : times f u x = f x * u x := rfl

theorem times_support (f : Window) (u : Site → ℝ) : (times f u).support ⊆ f.support :=
  Finsupp.support_onFinset_subset

theorem laplace_apply (f : Window) (x : Site) : scalarLaplace f x = lap f x := by
  rw [scalarLaplace_apply, lap]

/-- A function with small differences that vanishes at the origin. -/
structure Gentle (B : ℝ) (n : ℕ) (u : Site → ℝ) : Prop where
  zero : u 0 = 0
  slope : ∀ x k, |u (x + step k) - u x| ≤ B / 2 ^ n
  curve : ∀ x, |lap u x| ≤ B / 4 ^ n

theorem Gentle.back (h : Gentle B n u) (x : Site) (k : Fin 3) :
    |u (x - step k) - u x| ≤ B / 2 ^ n := by
  have := h.slope (x - step k) k
  rwa [sub_add_cancel, abs_sub_comm] at this

theorem Gentle.nonneg (h : Gentle B n u) : 0 ≤ B := by
  have := (abs_nonneg _).trans (h.curve 0)
  rwa [le_div_iff₀ (by positivity), zero_mul] at this

/-- The size of the function at the smaller scale. -/
def level (B : ℝ) (T n l : ℕ) : ℝ := 15 * 2 ^ T * B * (2 ^ l / 2 ^ n)

theorem Gentle.value (h : Gentle B n u) {x : Site} (hx : rad x ≤ 5 * 2 ^ l) :
    |u x| ≤ level B T n l := by
  have hB := h.nonneg
  have h1 := shift_le (div_nonneg hB (by positivity)) h.slope x
  rw [h.zero, sub_zero] at h1
  have h2 : (rad x : ℝ) ≤ 5 * 2 ^ l := by exact_mod_cast hx
  have h3 : (1:ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
  have h4 : 0 ≤ B * (2 ^ l / 2 ^ n) := by positivity
  calc _ ≤ 3 * (5 * 2 ^ l) * (B / 2 ^ n) := h1.trans (by gcongr)
    _ = 15 * (B * (2 ^ l / 2 ^ n)) := by ring
    _ ≤ 2 ^ T * (15 * (B * (2 ^ l / 2 ^ n))) := le_mul_of_one_le_left (by positivity) h3
    _ = _ := by rw [level]; ring

theorem level_nonneg (hB : 0 ≤ B) (T n l : ℕ) : 0 ≤ level B T n l := by
  unfold level
  positivity

theorem Gentle.product {K : ℝ} {f : Window} (h : Gentle B n u) (hf : Tame K l f)
    (hl : l ≤ n + T) (hs : ∀ x, 4 * 2 ^ l < rad x → f x = 0) (x : Site) :
    |times f u x| ≤ K * level B T n l ∧
      |scalarLaplace (times f u) x| ≤ 8 * (K * level B T n l) / 4 ^ l := by
  have hB := h.nonneg
  have hU := level_nonneg hB T n l
  have hK : 0 ≤ K := (abs_nonneg _).trans (hf 0).1
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  rw [laplace_apply, times_apply]
  rcases le_or_gt (rad x) (5 * 2 ^ l) with hx | hx
  · have h0 := h.value (T := T) hx
    have e1 : B / 2 ^ n ≤ level B T n l / 2 ^ l := by
      have h3 : (1:ℝ) ≤ 2 ^ T := one_le_pow₀ (by norm_num)
      have h4 : level B T n l / 2 ^ l = 15 * 2 ^ T * (B / 2 ^ n) := by rw [level]; field_simp
      rw [h4]
      exact le_mul_of_one_le_left (by positivity) (by linarith)
    have e2 : B / 4 ^ n ≤ level B T n l / 4 ^ l := by
      have h3 : (2:ℝ) ^ l ≤ 2 ^ n * 2 ^ T := by
        rw [← pow_add]
        exact pow_le_pow_right₀ (by norm_num) hl
      have h4 : level B T n l / 4 ^ l = 15 * B * (2 ^ T / (2 ^ n * 2 ^ l)) := by
        rw [level, show (4:ℝ) ^ l = 2 ^ l * 2 ^ l by rw [← mul_pow]; norm_num]
        field_simp
      rw [h4, show (4:ℝ) ^ n = 2 ^ n * 2 ^ n by rw [← mul_pow]; norm_num, div_eq_mul_inv]
      have h5 : ((2:ℝ) ^ n * 2 ^ n)⁻¹ ≤ 2 ^ T / (2 ^ n * 2 ^ l) := by
        rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith [mul_le_mul_of_nonneg_left h3 (by positivity : (0:ℝ) ≤ 2 ^ n)]
      calc _ ≤ B * (2 ^ T / (2 ^ n * 2 ^ l)) := mul_le_mul_of_nonneg_left h5 hB
        _ ≤ 15 * B * (2 ^ T / (2 ^ n * 2 ^ l)) :=
            mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    refine ⟨?_, hf.mul x hU h0 (fun k => (h.slope x k).trans e1) (fun k => (h.back x k).trans e1)
      ((h.curve x).trans e2)⟩
    rw [abs_mul]
    exact mul_le_mul (hf x).1 h0 (abs_nonneg _) hK
  · have h2 : lap (times f u) x = 0 := Energy.lap_outer (r := 4 * 2 ^ l)
      (fun y hy => by rw [times_apply, hs y hy, zero_mul]) (by omega)
    rw [h2, hs x (by omega), zero_mul, abs_zero]
    exact ⟨by positivity, by positivity⟩

/-- One piece of an annulus. -/
theorem layer (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hs : Sided i j ν) (B : ℝ) (T : ℕ) :
    ∃ (C : ℝ) (s l₀ : ℕ), 0 ≤ C ∧ ∀ (n l : ℕ) (p : Window) (u : Site → ℝ) (t : Fin 6), l₀ ≤ l →
      l ≤ n + T → IsSource p (2 ^ l / 1000) → Gentle B n u →
        defect i j ν p (((2:ℝ) ^ l / 2 ^ n)⁻¹ • scalarLaplace (times (piece l t) u))
          (((2:ℝ) ^ l / 2 ^ n)⁻¹ • scalarLaplace (times (piece l t) u)) ≤ C * cost i j ν s l := by
  obtain ⟨K, hK, hp⟩ := tame_piece
  obtain ⟨C, s, l₀, hC, hc⟩ := Triangle.Sector.defect_sector h hij hs (8 * (K * (15 * 2 ^ T * B)))
  refine ⟨C, s, l₀, hC, fun n l p u t hl hln hp0 hu => ?_⟩
  have hB := hu.nonneg
  have hr : (0:ℝ) < 2 ^ l / 2 ^ n := by positivity
  have key := hu.product (T := T) (hp l t) hln fun x hx => by
    by_contra h0
    exact absurd (piece_support (Finsupp.mem_support_iff.mpr h0)).2 (not_le.mpr hx)
  rw [← laplace_smul]
  refine hc l p _ t hl hp0 (fun x hx => ?_) (fun x => ?_) fun x => ?_
  · exact piece_support (times_support _ _ (Finsupp.support_smul hx))
  · rw [Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr), inv_mul_le_iff₀ hr]
    refine (key x).1.trans ?_
    rw [level]
    have : 0 ≤ K * (15 * 2 ^ T * B) * (2 ^ l / 2 ^ n) := by positivity
    linarith
  · rw [laplace_smul, Finsupp.smul_apply, smul_eq_mul, abs_mul, abs_of_pos (inv_pos.mpr hr),
      inv_mul_le_iff₀ hr]
    refine (key x).2.trans_eq ?_
    rw [level]
    ring

/-- The cutoff as a window. -/
def core (l : ℕ) : Window := Finsupp.onFinset (box (2 ^ (l + 1))) (half l) fun x hx => by
  by_contra h0
  rw [Radial.mem_box_iff, not_le] at h0
  exact hx (half_far h0.le)

theorem core_apply (l : ℕ) (x : Site) : core l x = half l x := rfl

theorem core_support (l : ℕ) : (core l).support ⊆ box (2 ^ (l + 1)) :=
  Finsupp.support_onFinset_subset

/-- The part next to the origin. -/
theorem core_defect (h : Threshold.BoundaryState β ν) (hij : i ≠ j) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ (n l r : ℕ) (p : Window) (B : ℝ) (T : ℕ) (u : Site → ℝ), l ≤ n + T → IsSource p r →
      r ≤ 2 ^ l → Gentle B n u →
        defect i j ν p (scalarLaplace (times (core l) u)) (scalarLaplace (times (core l) u)) ≤
          (C * 2 ^ T * B * (2 ^ l / 2 ^ n)) ^ 2 := by
  obtain ⟨K, hK, hc⟩ := tame_half
  refine ⟨750000 * 16 * 8 * K * 15, by positivity, fun n l r p B T u hln hp hr hu => ?_⟩
  have hB := hu.nonneg
  have h1 : 1 ≤ 2 ^ l := Nat.one_le_two_pow
  have hz (x : Site) (hx : 4 * 2 ^ l < rad x) : core l x = 0 := by
    rw [core_apply]
    exact half_far (by rw [pow_succ]; omega)
  have key := hu.product (T := T) (f := core l) (hc l) hln hz
  have hs : (scalarLaplace (times (core l) u)).support ⊆ box (2 ^ (l + 2)) := by
    intro x hx
    rw [Radial.mem_box_iff]
    by_contra h0
    refine Finsupp.mem_support_iff.mp hx ?_
    rw [laplace_apply]
    refine Energy.lap_outer (r := 2 ^ (l + 1)) (fun y hy => ?_) (by
      rw [pow_add] at h0 ⊢
      omega)
    rw [times_apply, core_apply, half_far hy.le, zero_mul]
  refine (defect_box h hij hp (hr.trans (Nat.pow_le_pow_right two_pos (Nat.le_add_right l 2)))
    (by have := level_nonneg hB T n l; positivity) hs fun x => (key x).2).trans_eq ?_
  congr 1
  rw [level, pow_add (4:ℝ) l 2]
  field_simp
  norm_num

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Far.Quiet
end
