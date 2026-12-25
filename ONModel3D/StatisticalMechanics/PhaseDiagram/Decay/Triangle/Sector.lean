module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle.Sector.Motion
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Ratio.Input
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.Summable

/-! The single step from its sectors beyond the six coordinate planes,
non-gaussianity/arrival/side.md, covering of the whole annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle

open Finset MeasureTheory
open Duration (Window window two)
open Infrared (scalarLaplace)
open Ratio (IsSource defect step)
open QuantumFieldTheory.SpinField.Critical.Charge (coord)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)} {β : ℝ}

namespace Sector

/-- A positive form of a sum is at most the number of terms times the sum of the forms. -/
theorem defect_sum (hp : Ratio.Positive i j ν) {p : Window} (h0 : 0 ≤ p) (f : Fin 6 → Window) :
    defect i j ν p (∑ s, f s) (∑ s, f s) ≤ 6 * ∑ s, defect i j ν p (f s) (f s) := by
  let B := Ratio.defectForm i j ν p
  have h1 : 0 ≤ ∑ s, ∑ t, B (f s - f t) (f s - f t) :=
    sum_nonneg fun s _ => sum_nonneg fun t _ => hp p _ h0
  have h2 : B (∑ s, f s) (∑ s, f s) = ∑ s, ∑ t, B (f s) (f t) := by
    simp only [map_sum, LinearMap.sum_apply]
    exact sum_comm
  have h3 : ∑ s, ∑ t, B (f t) (f s) = ∑ s, ∑ t, B (f s) (f t) := sum_comm
  simp only [map_sub, LinearMap.sub_apply, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, h3, nsmul_eq_mul, ← mul_sum] at h1
  change B (∑ s, f s) (∑ s, f s) ≤ 6 * ∑ s, B (f s) (f s)
  rw [h2]
  push_cast at h1
  linarith

theorem norm_window_le (hij : i ≠ j) (f : Window) (σ : SpinConfiguration N) :
    ‖window i j f σ‖ ≤ f.sum fun _ a => |a| := by
  refine (norm_sum_le _ _).trans (sum_le_sum fun x _ => ?_)
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
  exact mul_le_of_le_one_right (abs_nonneg _) (Growth.norm_coord_le hij _)

/-- A bound of the defect by the total weight. -/
theorem defect_le (hij : i ≠ j) {p : Window} {r : ℕ} (hp : IsSource p r) (f : Window) :
    defect i j ν p f f ≤ 2 * (f.sum fun _ a => |a|) ^ 2 := by
  set m := f.sum fun _ a => |a|
  have hm : 0 ≤ m := sum_nonneg fun _ _ => abs_nonneg _
  have h1 (σ : SpinConfiguration N) : ‖window i j p σ‖ ≤ 1 := by
    refine (norm_window_le hij p σ).trans_eq (Eq.trans ?_ hp.total)
    exact Finsupp.sum_congr fun x _ => abs_of_nonneg (hp.nonneg x)
  have h2 := norm_window_le hij f
  have h3 : |two i j ν p f| ≤ m := by
    rw [Ratio.two_eq]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_integral_le_of_norm_le_const (C := m) (.of_forall fun σ => ?_)).trans_eq (by simp)
    rw [norm_mul, RCLike.norm_conj]
    exact (mul_le_mul (h1 σ) (h2 σ) (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have h4 : |Duration.windowed i j ν {p, p} {f, f}| ≤ m ^ 2 := by
    rw [Ratio.windowed_eq]
    refine (Complex.abs_re_le_norm _).trans ?_
    refine (norm_integral_le_of_norm_le_const (C := m ^ 2)
      (.of_forall fun σ => ?_)).trans_eq (by simp)
    rw [norm_mul, norm_mul, norm_pow, RCLike.norm_conj, ← sq]
    exact (mul_le_mul (pow_le_one₀ (norm_nonneg _) (h1 σ))
      (pow_le_pow_left₀ (norm_nonneg _) (h2 σ) 2) (by positivity) zero_le_one).trans_eq (one_mul _)
  have h5 : two i j ν p f ^ 2 ≤ m ^ 2 := sq_le_sq' (abs_le.mp h3).1 (abs_le.mp h3).2
  rw [defect, ← sq]
  linarith [(abs_le.mp h4).1, sq_nonneg m]

theorem cost_pos (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (s l : ℕ) :
    0 < cost i j ν s l :=
  add_pos_of_pos_of_nonneg ((Energy.base h i j).excess_pos _)
    (Fourth.deficit_nonneg (fun f _ _ => Fourth.Cone.form_nonneg h hij f) _)

/-- The bound of `Sided` for a potential beyond any of the six coordinate planes. -/
theorem defect_sector (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hs : Sided i j ν) (K : ℝ) :
    ∃ (C : ℝ) (s l₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (p g : Window) (t : Fin 6), l₀ ≤ l →
      IsSource p (2 ^ l / 1000) →
      (∀ x ∈ g.support, 2 ^ l ≤ 4 * (sign t * x (side t)) ∧ Radial.rad x ≤ 4 * 2 ^ l) →
      (∀ x, |g x| ≤ K) → (∀ x, |scalarLaplace g x| ≤ K / 4 ^ l) →
        defect i j ν p (scalarLaplace g) (scalarLaplace g) ≤ C * cost i j ν s l := by
  obtain ⟨C, s, l₀, hC, h1⟩ := hs K
  refine ⟨C, s, l₀, hC, fun l p g t hl hp hg hK hL => ?_⟩
  rw [← defect_map h hij t, laplace_map]
  refine h1 l _ _ hl (source_map t hp) (fun x hx => ?_) (fun x => ?_) fun x => ?_
  · obtain ⟨h2, h3⟩ := hg _ (mem_map hx)
    rw [← turn_zero, turn_turn t x] at h2
    rw [rad_turn] at h3
    exact ⟨h2, h3⟩
  · rw [map_apply]
    exact hK _
  · rw [← laplace_map, map_apply]
    exact hL _

/-- The bound beyond the first coordinate plane holds in every direction. -/
theorem defect_piece (h : Threshold.BoundaryState β ν) (hij : i ≠ j) (hs : Sided i j ν) :
    ∃ (C : ℝ) (s l₀ : ℕ), 0 ≤ C ∧ ∀ (l : ℕ) (p : Window) (t : Fin 6), l₀ ≤ l →
      IsSource p (2 ^ l / 1000) → defect i j ν p (scalarLaplace (piece l t))
        (scalarLaplace (piece l t)) ≤ C * cost i j ν s l := by
  obtain ⟨K, hK⟩ := piece_bound
  obtain ⟨C, s, l₀, hC, h1⟩ := defect_sector h hij hs K
  exact ⟨C, s, l₀, hC, fun l p t hl hp => h1 l p _ t hl hp (fun _ hx => piece_support hx)
    (fun x => (hK l t x).1) fun x => (hK l t x).2⟩

end Sector

/-- The step near a source from the windows beyond one coordinate plane. -/
theorem one_step (h : Threshold.BoundaryState β ν) (_hN : 2 ≤ N.val) (hij : i ≠ j)
    (hp : Ratio.Positive i j ν) (hs : Sided i j ν) : OneStep i j ν := by
  obtain ⟨C, s, l₀, hC, h1⟩ := Sector.defect_piece h hij hs
  have hc := Sector.cost_pos h hij s
  let M (l : ℕ) : ℝ := 2 * ((step l).sum fun _ a => |a|) ^ 2 / cost i j ν s l
  have hM (l : ℕ) : 0 ≤ M l := div_nonneg (by positivity) (hc l).le
  have hM0 : 0 ≤ ∑ l ∈ range l₀, M l := sum_nonneg fun l _ => hM l
  refine ⟨36 * C + ∑ l ∈ range l₀, M l, s, by positivity, fun l p hS => ?_⟩
  rcases lt_or_ge l l₀ with hl | hl
  · calc _ ≤ 2 * ((step l).sum fun _ a => |a|) ^ 2 := Sector.defect_le hij hS _
      _ = M l * cost i j ν s l := (div_mul_cancel₀ _ (hc l).ne').symm
      _ ≤ _ := by
          refine mul_le_mul_of_nonneg_right ?_ (hc l).le
          have := single_le_sum (f := M) (fun k _ => hM k) (mem_range.mpr hl)
          linarith
  · rw [Sector.step_eq]
    calc _ ≤ 6 * ∑ t, defect i j ν p (scalarLaplace (Sector.piece l t))
            (scalarLaplace (Sector.piece l t)) := Sector.defect_sum hp hS.nonneg _
      _ ≤ 6 * ∑ _t : Fin 6, C * cost i j ν s l :=
          mul_le_mul_of_nonneg_left (sum_le_sum fun t _ => h1 l p t hl hS) (by norm_num)
      _ = 36 * C * cost i j ν s l := by simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) (hc l).le

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Triangle
end
