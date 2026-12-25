module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine.Shell
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Contact.Volume.Form
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Trace.Window
import Mathlib.Tactic.Linarith

/-! The square of the smallest fourth arm mass is paid by the deficit of one box,
from summable/contact.md (1). A box window of the magnetic size dominates a multiple
`R ^ (-1/2)` of every translate of an outer window by a site of a smaller box. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine

open Filter MeasureTheory
open Duration (Window window windowed two unit arm unit_nonneg)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)
open Threshold (BoundaryState)
open Ratio.Trace (slide slide_apply slide_nonneg)
open scoped ComplexConjugate

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {a b C c : ℝ} {R m : ℕ} {w : Window}

theorem window_slide (y : Site) (w : Window) (σ : SpinConfiguration N) :
    window i j (slide y w) σ = window i j w fun x => σ (y + x) := by
  rw [window, slide, Finsupp.sum_mapDomain_index (by simp) fun x r s => by push_cast; ring]
  simp only [add_comm _ y]
  rfl

theorem windowed_slide (h : IsTranslationInvariant ν) (y : Site) (P M : Multiset Window) :
    windowed i j ν (P.map (slide y)) (M.map (slide y)) = windowed i j ν P M := by
  have h₁ := Growth.integral_preserving (h y) (Duration.continuous_spread i j P M)
  rw [windowed, windowed, ← h₁]
  simp only [Duration.spread, Multiset.map_map, Function.comp_def, window_slide]

theorem slide_unit (y : Site) : slide y (unit 0) = unit y := by
  rw [slide, unit, Finsupp.mapDomain_single, zero_add, unit]

/-- The box window of the magnetic size. -/
def flat (M R : ℕ) (x : Site) : ℝ := if x ∈ box (M * R) then 1 / √R ^ 5 else 0

theorem flat_window {M : ℕ} (hM : 1 ≤ M) (R : ℕ) : Contact.IsWindow M R (flat M R) where
  nonneg x := by unfold flat; split_ifs <;> positivity
  height x := by
    unfold flat
    split_ifs
    · exact div_le_div_of_nonneg_right (by exact_mod_cast hM) (by positivity)
    · positivity
  support x hx := ite_eq_right hx

theorem cut_flat (M R : ℕ) :
    Contact.cut (box (M * R)) (flat M R) = (1 / √R ^ 5) • Fourth.cube (M * R) := by
  ext x
  rw [Finsupp.smul_apply, Fourth.cube_apply, Contact.cut, Finsupp.indicator_apply]
  split_ifs with h <;> simp [flat, h]

theorem form_smul (r : ℝ) (f : Site →₀ ℝ) :
    Fourth.form i j ν (r • f) (r • f) (r • f) (r • f) = r ^ 4 * Fourth.form i j ν f f f f := by
  have h (k : Fin N) (σ : SpinConfiguration N) :
      Fourth.field k (r • f) σ = r * Fourth.field k f σ := by
    rw [Fourth.field, Finsupp.sum_smul_index' fun _ => by simp, Fourth.field, Finsupp.mul_sum]
    exact Finsupp.sum_congr fun x _ => by rw [smul_eq_mul]; ring
  have h₂ : Fourth.green i ν (r • f) (r • f) = r ^ 2 * Fourth.green i ν f f := by
    rw [Fourth.green, Fourth.green, ← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by simp only [h]; ring)
  have h₄ : (∫ σ, Fourth.field i (r • f) σ * Fourth.field i (r • f) σ *
      (Fourth.field j (r • f) σ * Fourth.field j (r • f) σ) ∂ν.toMeasure) =
      r ^ 4 * ∫ σ, Fourth.field i f σ * Fourth.field i f σ *
        (Fourth.field j f σ * Fourth.field j f σ) ∂ν.toMeasure := by
    rw [← integral_const_mul]
    exact integral_congr_ae (.of_forall fun σ => by simp only [h]; ring)
  simp only [Fourth.form, Fourth.cross, h₂, h₄]
  ring

/-- The deficit of the box window at a dyadic radius. -/
theorem deficit_flat (h : BoundaryState β ν) (hij : i ≠ j) (q n : ℕ) :
    Contact.deficit ν.toMeasure i j (box (2 ^ q * 2 ^ n)) (flat (2 ^ q) (2 ^ n)) =
      4 * 1024 ^ q * Fourth.deficit i j ν (n + q) := by
  have hr : (0 : ℝ) < ((2 ^ n : ℕ) : ℝ) := by positivity
  have h₁ : (1 / √((2 ^ n : ℕ) : ℝ) ^ 5) ^ 4 = 1 / 1024 ^ n := by
    rw [div_pow, one_pow, ← pow_mul, show 5 * 4 = 2 * 10 by norm_num, pow_mul, Real.sq_sqrt hr.le]
    push_cast
    rw [← pow_mul, mul_comm n, pow_mul]
    norm_num
  rw [Contact.deficit_form h.isotropic hij, cut_flat, form_smul, h₁, Fourth.deficit,
    show 2 ^ q * 2 ^ n = 2 ^ (n + q) by rw [← pow_add, add_comm], pow_add (1024 : ℝ)]
  field_simp

theorem corr_eq (S : Finset Site) (f : Site → ℝ) (y : Site) :
    Contact.corr ν.toMeasure (fun σ => coord i j (σ y) ^ 4 * conj (Contact.wave i j S f σ) ^ 4) =
      windowed i j ν (.replicate 4 (unit y)) (.replicate 4 (Contact.cut S f)) := by
  have h (σ : SpinConfiguration N) : window i j (Contact.cut S f) σ = Contact.wave i j S f σ := by
    have hS : (Contact.cut S f).support ⊆ S := Finsupp.support_indicator_subset S fun x _ => f x
    rw [window, Finsupp.sum, Contact.wave]
    refine (Finset.sum_subset hS fun x _ hx => ?_).trans (Finset.sum_congr rfl fun x hx => ?_)
    · rw [Finsupp.notMem_support_iff.mp hx, Complex.ofReal_zero, zero_mul]
    · rw [Contact.cut, Finsupp.indicator_of_mem hx]
  rw [Contact.corr, windowed]
  congr 2
  funext σ
  simp only [Duration.spread, Multiset.map_replicate, Multiset.prod_replicate,
    Duration.window_unit, h]

/-- The box window lies above a multiple of the translates of an outer window. -/
theorem slide_le (hR : 0 < R) (hc : 0 < c) (hC : 0 < C) (hg : c ≤ R * axial i j ν R)
    (hb : b ≤ m) {M : ℕ} (hM : m + 1 ≤ M) (hw : IsShell i j ν a b C R w) {y : Site}
    (hy : y ∈ box R) :
    (c / (C * √R)) • slide y w ≤ Contact.cut (box (M * R)) (flat M R) := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  intro x
  rw [Finsupp.smul_apply, slide_apply, smul_eq_mul]
  have h₀ : 0 ≤ Contact.cut (box (M * R)) (flat M R) x := by
    rw [Contact.cut, Finsupp.indicator_apply]
    split_ifs
    · exact (flat_window (by omega) R).nonneg x
    · rfl
  by_cases hx : w (x - y) = 0
  · rwa [hx, mul_zero]
  have hx' : x ∈ box (M * R) := by
    have h₁ := shell_support hR hb hw (Finsupp.mem_support_iff.mpr hx)
    rw [Pressure.box_mem_iff] at h₁ hy ⊢
    intro k
    have h₂ := h₁ k
    have h₃ := hy k
    have h₄ : ((m * R : ℕ) : ℤ) + R ≤ ((M * R : ℕ) : ℤ) := by
      exact_mod_cast (by nlinarith : m * R + R ≤ M * R)
    rw [Pi.sub_apply] at h₂
    constructor <;> linarith [h₂.1, h₂.2, h₃.1, h₃.2]
  rw [Contact.cut, Finsupp.indicator_of_mem hx', flat, ite_eq_left hx']
  have hs := Real.sqrt_pos.mpr hR'
  have hq : √(R : ℝ) ^ 2 = R := Real.sq_sqrt hR'.le
  have h₁ : w (x - y) ≤ C / (c * R ^ 2) := by
    refine (hw.height _).trans (div_le_div_of_nonneg_left hC.le (by positivity) ?_)
    calc
      c * (R : ℝ) ^ 2 ≤ R * axial i j ν R * R ^ 2 := by gcongr
      _ = _ := by ring
  calc
    _ ≤ c / (C * √R) * (C / (c * R ^ 2)) := by gcongr
    _ = 1 / √(R : ℝ) ^ 5 := by
      rw [show √(R : ℝ) ^ 5 = (√(R : ℝ) ^ 2) ^ 2 * √R by ring, hq]
      field_simp

/-- The contact of the box window contains the arm mass of each outer window. -/
theorem arm_le_touch (h : BoundaryState β ν) (hij : i ≠ j) (hR : 0 < R) (hc : 0 < c)
    (hC : 0 < C) (hg : c ≤ R * axial i j ν R) (hb : b ≤ m) {M : ℕ} (hM : m + 1 ≤ M)
    (hw : IsShell i j ν a b C R w) :
    (c / C) ^ 4 * arm i j ν w 4 ≤
      Contact.touch ν.toMeasure i j (box (M * R)) (flat M R) (box R) / R := by
  have hR' : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have h₀ : 0 ≤ Contact.cut (box (M * R)) (flat M R) := fun x => by
    rw [Contact.cut, Finsupp.indicator_apply]
    split_ifs
    · exact (flat_window (by omega) R).nonneg x
    · rfl
  have h₁ (y : Site) (hy : y ∈ box R) : (c / (C * √R)) ^ 4 * arm i j ν w 4 ≤
      Contact.corr ν.toMeasure (fun σ => coord i j (σ y) ^ 4 *
        conj (Contact.wave i j (box (M * R)) (flat M R) σ) ^ 4) / 24 := by
    have h₂ := windowed_mono h hij (P := .replicate 4 (unit y)) (fun v hv => by
      rw [Multiset.eq_of_mem_replicate hv]; exact unit_nonneg y)
      (u := slide y w) (slide_nonneg y hw.nonneg) h₀ (by positivity)
      (slide_le hR hc hC hg hb hM hw hy) 4
    have h₃ := windowed_slide (i := i) (j := j) h.stationary y (.replicate 4 (unit 0)) (.replicate 4 w)
    rw [Multiset.map_replicate, Multiset.map_replicate, slide_unit] at h₃
    rw [h₃] at h₂
    rw [corr_eq, arm, Duration.row, Multiset.replicate_zero, zero_add, Nat.sub_zero,
      show ((Nat.factorial 4 : ℕ) : ℝ) = 24 by norm_num [Nat.factorial], ← mul_div_assoc]
    exact div_le_div_of_nonneg_right h₂ (by norm_num)
  have h₂ := Finset.sum_le_sum h₁
  rw [Finset.sum_const, nsmul_eq_mul] at h₂
  have h₃ : (R : ℝ) ^ 3 ≤ (box R).card := by
    exact_mod_cast QuantumFieldTheory.SpinField.Critical.cube_le_card_box R
  have h₄ : 0 ≤ arm i j ν w 4 := arm_nonneg h hij hw.nonneg 4
  rw [le_div_iff₀ hR']
  refine le_trans ?_ h₂
  calc
    (c / C) ^ 4 * arm i j ν w 4 * R = (R : ℝ) ^ 3 * ((c / (C * √R)) ^ 4 * arm i j ν w 4) := by
      have hq : √(R : ℝ) ^ 4 = R ^ 2 := by
        rw [show 4 = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hR'.le]
      rw [div_pow, div_pow, mul_pow, hq]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right h₃ (by positivity)

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Combine
end
