module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Steady

/-!
# The functional along moving sites

The cells of the points of a word can be replaced by every sequence of
sites whose positions converge to these points. This is the only passage
from lattice sites to points.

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

/-- Convergence along all sites with the right positions. -/
theorem Extremal.moves (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) : Moves ν z a b r h := by
  intro m l y hy x hx
  obtain ⟨ρ, δ, hρ, hδ, hδ', hs⟩ := cells_spread hy
  obtain ⟨C, ω, hC, hω, hc⟩ := he.ratio_change hν hS hl ht hp m hρ hδ hδ'
  obtain ⟨B, hB, hb⟩ := letters_first (ρ := ρ) hν hS hl ht hp m hδ hδ'
  obtain ⟨D, hD, hd⟩ := he.ratio_extent (ρ := ρ) hν ht hρ
  let u (j : ℕ) (i : Fin m) := cell (mesh (r j)) (y i)
  have hspread : ∀ᶠ j in atTop, Spread ρ δ (r j) (u j) := he.radii.eventually hs
  have hbase : Tendsto (ratio ν a b r h fun j => letters z (r j) l (u j)) (hyperfilter ℕ)
      (𝓝 (functional ν z a b r h (Functional.word l y))) := by
    have hform : (fun j => letters z (r j) l (u j)) =
        fun j => reading z (r j) (Functional.word l y) :=
      funext fun j => (reading_letters z (r j) l y).symm
    rw [functional, value, ← hform]
    refine tends_limit (C := D * B) (hyper_le ?_)
    filter_upwards [hd, he.radii.eventually hb, hspread] with j h₁ h₂ h₃
    obtain ⟨h₄, h₅⟩ := h₂ l (u j) h₃
    exact (h₁ _ (letters_bounded z (r j) l (u j)) h₄).trans (mul_le_mul_of_nonneg_left h₅ hD.le)
  let g (j : ℕ) : ℝ := ‖position (mesh (r j)) ∘ x j - y‖
  have hg : Tendsto g (hyperfilter ℕ) (𝓝 0) := by
    have h := (hx.sub_const y).norm
    rwa [sub_self, norm_zero] at h
  let L (j : ℕ) : ℕ := ⌈g j * r j⌉₊ + 2
  have hpos : ∀ᶠ j in atTop, 1 ≤ r j := he.radii.eventually_ge_atTop 1
  have hLr : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), (L j : ℝ) / r j ≤ g j + 3 / r j := by
    filter_upwards [hyper_le hpos] with j hj
    have hr₀ : (0 : ℝ) < r j := by exact_mod_cast hj
    have hg₀ : 0 ≤ g j := norm_nonneg _
    have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ g j * r j)).le
    rw [div_le_iff₀ hr₀, add_mul, div_mul_cancel₀ _ hr₀.ne']
    change ((⌈g j * r j⌉₊ + 2 : ℕ) : ℝ) ≤ _
    push_cast
    linarith only [this]
  have hsmall : Tendsto (fun j => g j + 3 / (r j : ℝ)) (hyperfilter ℕ) (𝓝 0) := by
    have h₁ : Tendsto (fun j => 3 / (r j : ℝ)) (hyperfilter ℕ) (𝓝 0) := fun U hU =>
      hyper_le ((((tendsto_natCast_atTop_atTop (R := ℝ)).comp he.radii).const_div_atTop 3) hU)
    simpa only [add_zero] using hg.add h₁
  have hmove : ∀ᶠ j in (hyperfilter ℕ : Filter ℕ), ∀ i, x j i - u j i ∈ box (L j) := by
    filter_upwards [hyper_le hpos] with j hj i
    have hr₀ : (0 : ℝ) < r j := by exact_mod_cast hj
    have h₁ := cell_close hj (y i)
    have h₂ : ‖real (x j i) - (r j : ℝ) • y i‖ ≤ g j * r j := by
      have hp : real (x j i) = (r j : ℝ) • position (mesh (r j)) (x j i) := by
        funext k
        change (x j i k : ℝ) = r j * ((mesh (r j)).val * (x j i k : ℝ))
        rw [mesh_val hj]
        field_simp
      rw [hp, ← smul_sub, norm_smul, Real.norm_natCast, mul_comm]
      exact mul_le_mul_of_nonneg_right
        (norm_le_pi_norm (position (mesh (r j)) ∘ x j - y) i) hr₀.le
    have h₃ := norm_sub_le (real (x j i) - (r j : ℝ) • y i) (real (u j i) - (r j : ℝ) • y i)
    rw [sub_sub_sub_cancel_right, ← real_sub, real_norm] at h₃
    have h₄ := Nat.le_ceil (g j * r j)
    refine box_real.mpr ?_
    change _ ≤ ((⌈g j * r j⌉₊ + 2 : ℕ) : ℝ)
    push_cast
    linarith only [h₁, h₂, h₃, h₄]
  have hform : (fun j => ∏ i, shift (x j i) (slot z (r j) (l i))) =
      fun j => letters z (r j) l (x j) := funext fun j => (letters_apply z (r j) l (x j)).symm
  rw [hform]
  have hdiff : Tendsto (fun j => ratio ν a b r h (fun j => letters z (r j) l (x j)) j -
      ratio ν a b r h (fun j => letters z (r j) l (u j)) j) (hyperfilter ℕ) (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (by simpa only [mul_zero] using hsmall.const_mul C)
    filter_upwards [hyper_le hc, hyper_le hspread, hmove, hLr, hyper_le hpos,
      hsmall.eventually_le_const hω] with j h₁ h₂ h₃ h₄ h₅ h₆
    have hr₀ : (0 : ℝ) < r j := by exact_mod_cast h₅
    refine (h₁ l (u j) (x j) h₂ (L j) (show 1 ≤ ⌈g j * r j⌉₊ + 2 by omega) ((div_le_iff₀ hr₀).mp (h₄.trans h₆)) h₃).trans ?_
    exact mul_le_mul_of_nonneg_left h₄ hC.le
  have h := hdiff.add hbase
  simpa only [sub_add_cancel, zero_add] using h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
