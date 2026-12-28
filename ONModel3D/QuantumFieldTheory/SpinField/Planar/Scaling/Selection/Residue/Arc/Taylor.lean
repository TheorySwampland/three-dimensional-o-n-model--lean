module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Arc.Power
public import UniqueCFT.Analysis.Rigidity.Approx.Taylor
public import UniqueCFT.Analysis.Rigidity.Approx.Evaluation
import Mathlib.Tactic.Positivity

/-! Banach-valued coordinate coefficients. Use the same ordered words
and multiplicities as the scalar Taylor map in Rigidity.Approx, with
the summation performed in the table space before taking the norm. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue

open Filter Finset UniqueCFT.Rigidity.Approx
open scoped Topology NNReal ENNReal

variable {ι : Type} [Fintype ι] [DecidableEq ι]
    {T : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
    (p : FormalMultilinearSeries ℝ (ι → ℝ) T)

def coordinate (β : ι →₀ ℕ) : T :=
  ∑ w : Fin β.degree → ι with counts w = β, p _ (letter w)

private theorem coordinate_eq {β : ι →₀ ℕ} {n : ℕ} (h : β.degree = n) :
    coordinate p β = ∑ w : Fin n → ι with counts w = β, p n (letter w) := by
  subst n
  rfl

theorem coordinate_level (n : ℕ) (y : ι → ℝ) :
    (∑ β ∈ level ι n, mono β y • coordinate p β) = p n (fun _ => y) := by
  let e (j : ι) : ι → ℝ := Pi.single j 1
  have hy : (∑ j, y j • e j) = y := by
    ext i
    simp [e, Pi.single_apply]
  have he := (p n).map_sum (α := fun _ => ι) (fun _ j => y j • e j)
  simp only [hy] at he
  rw [he, ← sum_fiberwise_of_maps_to (s := univ) (t := level ι n) (g := counts)
    (fun (w : Fin n → ι) _ => mem_level.mpr (degree_counts w))]
  refine sum_congr rfl fun β hβ => ?_
  rw [coordinate_eq p (mem_level.mp hβ), smul_sum]
  refine sum_congr rfl fun w hw => ?_
  rw [← (mem_filter.mp hw).2, mono, prod_counts, (p n).map_smul_univ
    (fun i => y (w i)) (fun i => e (w i))]
  rfl

private theorem coordinate_norm {n : ℕ} (s : Finset (ι →₀ ℕ)) (hs : ∀ β ∈ s, β.degree = n) :
    (∑ β ∈ s, ‖coordinate p β‖) ≤ (Fintype.card ι : ℝ) ^ n * ‖p n‖ := by
  have hu (w : Fin n → ι) : ‖p n (letter w)‖ ≤ ‖p n‖ := by
    simpa only [letter, Pi.norm_single, norm_one, prod_const_one, mul_one] using
      (p n).le_opNorm (letter w)
  refine le_trans (b := ∑ β ∈ s, ∑ w : Fin n → ι with counts w = β, ‖p n‖) ?_ ?_
  · refine sum_le_sum fun β hβ => ?_
    rw [coordinate_eq p (hs β hβ)]
    exact norm_sum_le_of_le _ fun w _ => hu w
  rw [sum_fiberwise_eq_sum_filter]
  refine (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => norm_nonneg _)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow]

private theorem summable_coordinate (hp : 0 < p.radius) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), Summable fun β : ι →₀ ℕ => ‖coordinate p β‖ * r ^ β.degree := by
  obtain ⟨s, hs, hu⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hp
  have hs' : 0 < (s : ℝ) := by simpa using ENNReal.coe_pos.mp hs
  have hh := p.summable_norm_mul_pow hu
  have hl : Tendsto (fun r : ℝ => (Fintype.card ι : ℝ) * r) (𝓝[>] 0) (𝓝 0) := by
    simpa only [id_eq, mul_zero] using
      (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)) (a := 0))).const_mul
        (Fintype.card ι : ℝ)
  filter_upwards [hl.eventually_le_const hs', self_mem_nhdsWithin] with r hr hr'
  have h₀ : 0 ≤ r := (show 0 < r from hr').le
  refine summable_of_sum_le (fun _ => mul_nonneg (norm_nonneg _) (pow_nonneg h₀ _))
    (c := ∑' n, ‖p n‖ * (s : ℝ) ^ n) fun t => ?_
  let S := t.image Finsupp.degree
  rw [← sum_fiberwise_of_maps_to (s := t) (t := S) (g := Finsupp.degree)
    (fun _ h => mem_image_of_mem _ h)]
  refine (sum_le_sum ?_).trans (hh.sum_le_tsum S fun _ _ => by positivity)
  intro n _
  let A := t.filter fun β => β.degree = n
  have he : ∀ β ∈ A, β.degree = n := fun _ h => (mem_filter.mp h).2
  calc
    _ = (∑ β ∈ A, ‖coordinate p β‖) * r ^ n := by
      rw [sum_mul]
      exact sum_congr rfl fun β hβ => by rw [he β hβ]
    _ ≤ (Fintype.card ι : ℝ)^n * ‖p n‖ * r^n :=
      mul_le_mul_of_nonneg_right (coordinate_norm p A he) (pow_nonneg h₀ _)
    _ = ‖p n‖ * ((Fintype.card ι : ℝ) * r)^n := by rw [mul_pow, mul_comm _ ‖p n‖, mul_assoc]
    _ ≤ ‖p n‖ * (s : ℝ)^n := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by positivity) hr n) (norm_nonneg _)

variable [CompleteSpace T]

theorem coordinate_expansion {f : (ι → ℝ) → T} (hf : HasFPowerSeriesAt f p 0) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), (Summable fun β : ι →₀ ℕ => ‖coordinate p β‖ * r ^ β.degree) ∧
      ∀ y, ‖y‖ ≤ r → HasSum (fun β => mono β y • coordinate p β) (f y) := by
  obtain ⟨s, hs, he⟩ := Metric.nhds_basis_closedBall.eventually_iff.mp hf.eventually_hasSum
  obtain ⟨_, hp⟩ := hf
  filter_upwards [summable_coordinate p (hp.r_pos.trans_le hp.r_le),
    (eventually_le_nhds hs).filter_mono nhdsWithin_le_nhds] with r hr hle
  refine ⟨hr, fun y hy => ?_⟩
  have hm := he (show y ∈ Metric.closedBall (0 : ι → ℝ) s by
    rw [Metric.mem_closedBall, dist_zero_right]; exact hy.trans hle)
  rw [zero_add] at hm
  have hu : Summable fun β => mono β y • coordinate p β :=
    Summable.of_norm_bounded hr fun β => by
      rw [norm_smul, Real.norm_eq_abs, mul_comm]
      exact mul_le_mul_of_nonneg_left ((abs_mono_le β y).trans
        (pow_le_pow_left₀ (norm_nonneg _) hy _)) (norm_nonneg _)
  have hg := group_degree hu.hasSum Finsupp.degree (level ι) (fun _ _ => mem_level)
  simp only [coordinate_level] at hg
  exact hu.hasSum_iff.mpr (hg.unique hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue
end
