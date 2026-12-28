module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Moving

/-!
# Cells of a word and convergence along moving sites

The cells of separated points are separated sites. Together with the
Lipschitz bound this identifies the functional on a word with the limit
along every sequence of sites converging to its points.

-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector

open Critical NonGaussian MeasureTheory Filter
open Stress.Fixed Stress.Fixed.Construction
open Stress.Fixed.Construction.Displacement
open Stress.Fixed.Construction.Displacement.Odd
open Shell (mirror mirror_nonneg)
open StatisticalMechanics.PhaseDiagram (rotateConfig)
open QFTInfra.LatticeMaximalCorrelation (shift axisReflection)
open Displacement.Fold (both pair side window scale top offset M skew)
open Displacement.Posterior (Local)
open Displacement.Report.Projection (turn)
open scoped Topology

open Gap.Compact (ApartAt)
open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress (position)
open Stress.Fixed.Construction.Response (mesh mesh_val)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {m a b : ℕ}
  {η ρ δ : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem Extremal.radii (he : Extremal ν a b η r h A) : Tendsto r atTop atTop :=
  tendsto_atTop_mono he.large tendsto_id

/-- The real point of a site, before division by the resolution. -/
def real (x : Site) : Point 2 := fun i => (x i : ℝ)

theorem real_sub (x y : Site) : real (x - y) = real x - real y := by
  funext i
  simp [real]

theorem real_norm (x : Site) : ‖real x‖ = ‖x‖ := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg (norm_nonneg x)).mpr fun i => ?_)
    ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun i => ?_)
  · refine le_trans (le_of_eq ?_) (norm_le_pi_norm x i)
    rw [Int.norm_eq_abs, real, Real.norm_eq_abs]
  · refine le_trans (le_of_eq ?_) (norm_le_pi_norm (real x) i)
    rw [Int.norm_eq_abs, real, Real.norm_eq_abs]

theorem cell_close {n : ℕ} (hn : 0 < n) (p : Point 2) :
    ‖real (cell (mesh n) p) - (n : ℝ) • p‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i => ?_
  have hc : (cell (mesh n) p) i = ⌊(n : ℝ) * p i⌋ := by
    change ⌊p i / (mesh n).val⌋ = _
    rw [mesh_val hn, div_inv_eq_mul, mul_comm]
  rw [Pi.sub_apply, real, hc, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_le]
  constructor
  · linarith only [Int.lt_floor_add_one ((n : ℝ) * p i)]
  · linarith only [Int.floor_le ((n : ℝ) * p i)]

theorem cell_norm {n : ℕ} (hn : 0 < n) (p : Point 2) :
    ‖cell (mesh n) p‖ ≤ n * ‖p‖ + 1 := by
  have h := norm_add_le (real (cell (mesh n) p) - (n : ℝ) • p) ((n : ℝ) • p)
  rw [sub_add_cancel, real_norm, norm_smul, Real.norm_natCast] at h
  linarith only [h, cell_close hn p]

theorem cell_dist {n : ℕ} (hn : 0 < n) (p q : Point 2) :
    (n : ℝ) * dist p q - 2 ≤ dist (cell (mesh n) p) (cell (mesh n) q) := by
  have h₁ := cell_close hn p
  have h₂ := cell_close hn q
  have he : (n : ℝ) • (p - q) = (real (cell (mesh n) p) - real (cell (mesh n) q)) -
      (real (cell (mesh n) p) - (n : ℝ) • p) + (real (cell (mesh n) q) - (n : ℝ) • q) := by
    rw [smul_sub]
    abel
  have h₃ := norm_add_le ((real (cell (mesh n) p) - real (cell (mesh n) q)) -
    (real (cell (mesh n) p) - (n : ℝ) • p)) (real (cell (mesh n) q) - (n : ℝ) • q)
  have h₄ := norm_sub_le (real (cell (mesh n) p) - real (cell (mesh n) q))
    (real (cell (mesh n) p) - (n : ℝ) • p)
  rw [← he, norm_smul, Real.norm_natCast, ← dist_eq_norm] at h₃
  rw [dist_eq_norm (cell (mesh n) p), ← real_norm, real_sub]
  linarith only [h₁, h₂, h₃, h₄]

/-- The cells of distinct points are spread at every fine resolution. -/
theorem cells_spread {y : Config 2 m} (hy : Function.Injective y) :
    ∃ ρ δ : ℝ, 0 ≤ ρ ∧ 0 < δ ∧ δ ≤ 1 ∧ ∀ᶠ n : ℕ in atTop,
      Spread ρ δ n fun i => cell (mesh n) (y i) := by
  have hex : ∃ d : ℝ, 0 < d ∧ ∀ i k, i ≠ k → d ≤ dist (y i) (y k) := by
    let s := (Finset.univ : Finset (Fin m × Fin m)).filter fun p => p.1 ≠ p.2
    rcases s.eq_empty_or_nonempty with hs | hs
    · refine ⟨1, one_pos, fun i k hik => ?_⟩
      have : (i, k) ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩
      rw [hs] at this
      exact (Finset.notMem_empty _ this).elim
    · obtain ⟨p, hp, hm⟩ := s.exists_min_image (fun p => dist (y p.1) (y p.2)) hs
      refine ⟨dist (y p.1) (y p.2), dist_pos.mpr (hy.ne (Finset.mem_filter.mp hp).2),
        fun i k hik => hm (i, k) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hik⟩)⟩
  obtain ⟨d, hd, hyd⟩ := hex
  refine ⟨‖y‖ + 1, min 1 (d / 2), by positivity, by positivity, min_le_left _ _, ?_⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop (4 / d)] with n hn hnd
  have hn₀ : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h₄ : 4 ≤ n * d := (div_le_iff₀ hd).mp hnd
  refine ⟨fun i => (cell_norm hn (y i)).trans ?_, fun i k hik => ?_⟩
  · have := mul_le_mul_of_nonneg_left (norm_le_pi_norm y i) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [this, hn₀]
  · refine le_trans ?_ (cell_dist hn (y i) (y k))
    have h₁ := mul_le_mul_of_nonneg_left (hyd i k hik) (Nat.cast_nonneg (α := ℝ) n)
    have h₂ := mul_le_mul_of_nonneg_right (min_le_right 1 (d / 2)) (Nat.cast_nonneg (α := ℝ) n)
    linarith only [h₁, h₂, h₄]

theorem reading_letters (z : Spacing → Spacing) (n : ℕ) (l : Fin m → Base) (y : Config 2 m) :
    reading z n (Functional.word l y) = letters z n l fun i => cell (mesh n) (y i) := by
  rw [letters_apply, reading, Functional.word, Multiset.map_map]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
