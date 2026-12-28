module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Flip

/-!
# The field continuous

The value depends continuously on the points of the word as long as they
stay distinct. The rate is linear in the displacement.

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
open Displacement.Report.Projection renaming turn → recolor
open scoped Topology

open Critical.Interaction hiding radius
open Scaling
open QFTInfra.CFT QFTInfra.Field.CorrelationFunction QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Stress.Fixed.Gap.Screen.Flow (BoundedPrediction)
open Lattice.Bound (Base)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- The value is the limit at the cells. -/
theorem Extremal.at_cells (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) {n : ℕ} (l : Fin n → Base) {y : Config 2 n}
    (hy : Function.Injective y) :
    Tendsto (ratio ν a b r h fun j => letters z (r j) l fun i => cell (mesh (r j)) (y i))
      (hyperfilter ℕ) (𝓝 (functional ν z a b r h (Functional.word l y))) := by
  have hm : Moves ν z a b r h := he.moves hν hS hl ht hp
  have hu : ∀ᶠ j in atTop, ∀ i, ‖real (cell (mesh (r j)) (y i)) - (r j : ℝ) • y i‖ ≤ 1 := by
    filter_upwards [he.radii.eventually_gt_atTop 0] with j hj i
    exact cell_close hj (y i)
  have h₁ := hm l y hy (fun j i => cell (mesh (r j)) (y i))
    ((positions_tend he.radii hu).mono_left hyper_top)
  rwa [letters_family] at h₁

/-- The field continuous of the source, for all labels. -/
theorem Extremal.continuous (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hl : IsConformalScalingLimit ν S z μ F W K Δ) (ht : BoundedTwist)
    (hp : BoundedPrediction) {n : ℕ} (l : Fin n → Base) :
    ContinuousOn (fun y : Config 2 n => functional ν z a b r h (Functional.word l y))
      {y | Function.Injective y} := by
  intro y hy
  obtain ⟨ρ, δ, hρ, hδ, hδ', hs⟩ := cells_spread hy
  obtain ⟨C, ω, hC, hω, hc⟩ := he.ratio_change hν hS hl ht hp n hρ hδ hδ'
  have hpos := he.radii.eventually_gt_atTop 0
  have hbound (x : Config 2 n) (hx : Function.Injective x) (hxy : ‖x - y‖ < ω) :
      |functional ν z a b r h (Functional.word l x) -
        functional ν z a b r h (Functional.word l y)| ≤ C * ‖x - y‖ := by
    have hlim := ((he.at_cells hν hS hl ht hp l hx).sub (he.at_cells hν hS hl ht hp l hy)).abs
    have hinv : Tendsto (fun j => 4 / (r j : ℝ)) (hyperfilter ℕ) (𝓝 0) :=
      ((tendsto_natCast_atTop_atTop.comp he.radii).const_div_atTop 4).mono_left hyper_top
    have hrate : Tendsto (fun j => C * (‖x - y‖ + 4 / (r j : ℝ))) (hyperfilter ℕ)
        (𝓝 (C * ‖x - y‖)) := by
      simpa only [add_zero] using (hinv.const_add ‖x - y‖).const_mul C
    refine le_of_tendsto_of_tendsto hlim hrate ?_
    filter_upwards [hyper_le hc, hyper_le (he.radii.eventually hs), hyper_le hpos,
      hinv.eventually_le_const (sub_pos.mpr hxy)] with j h₁ h₂ h₃ h₄
    have hr₀ : (0 : ℝ) < r j := by exact_mod_cast h₃
    let L : ℕ := ⌈‖x - y‖ * r j⌉₊ + 2
    have hL : (L : ℝ) / r j ≤ ‖x - y‖ + 4 / r j := by
      have := (Nat.ceil_lt_add_one (by positivity : 0 ≤ ‖x - y‖ * r j)).le
      rw [div_le_iff₀ hr₀, add_mul, div_mul_cancel₀ _ hr₀.ne']
      change ((⌈‖x - y‖ * r j⌉₊ + 2 : ℕ) : ℝ) ≤ _
      push_cast
      linarith only [this]
    have hbox (i : Fin n) : cell (mesh (r j)) (x i) - cell (mesh (r j)) (y i) ∈ box L := by
      have e₁ := cell_close h₃ (x i)
      have e₂ := cell_close h₃ (y i)
      have e₃ : real (cell (mesh (r j)) (x i) - cell (mesh (r j)) (y i)) =
          (real (cell (mesh (r j)) (x i)) - (r j : ℝ) • x i) -
            (real (cell (mesh (r j)) (y i)) - (r j : ℝ) • y i) + (r j : ℝ) • (x i - y i) := by
        rw [real_sub, smul_sub]
        abel
      have e₄ := (norm_add_le ((real (cell (mesh (r j)) (x i)) - (r j : ℝ) • x i) -
        (real (cell (mesh (r j)) (y i)) - (r j : ℝ) • y i)) ((r j : ℝ) • (x i - y i))).trans
          (add_le_add_left (norm_sub_le _ _) _)
      rw [← e₃, real_norm, norm_smul, Real.norm_natCast] at e₄
      have e₅ := mul_le_mul_of_nonneg_left (norm_le_pi_norm (x - y) i) hr₀.le
      have e₆ := Nat.le_ceil (‖x - y‖ * r j)
      refine box_real.mpr ?_
      change _ ≤ ((⌈‖x - y‖ * r j⌉₊ + 2 : ℕ) : ℝ)
      push_cast
      have e₇ : (r j : ℝ) * ‖x i - y i‖ ≤ r j * ‖x - y‖ := e₅
      linarith only [e₁, e₂, e₄, e₆, e₇]
    refine (h₁ l _ _ h₂ L (show 1 ≤ ⌈‖x - y‖ * r j⌉₊ + 2 by omega) ?_ hbox).trans
      (mul_le_mul_of_nonneg_left hL hC.le)
    refine (div_le_iff₀ hr₀).mp (hL.trans ?_)
    linarith only [h₄]
  refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
  have hlim : Tendsto (fun x : Config 2 n => C * ‖x - y‖) (𝓝[{y | Function.Injective y}] y)
      (𝓝 0) := by
    have h₁ : Tendsto (fun x : Config 2 n => ‖x - y‖) (𝓝 y) (𝓝 0) :=
      tendsto_iff_norm_sub_tendsto_zero.mp tendsto_id
    simpa only [mul_zero] using (h₁.mono_left nhdsWithin_le_nhds).const_mul C
  refine squeeze_zero' (.of_forall fun _ => norm_nonneg _) ?_ hlim
  have hnear : ∀ᶠ x in 𝓝[{y | Function.Injective y}] y, ‖x - y‖ < ω := by
    refine nhdsWithin_le_nhds ?_
    filter_upwards [Metric.ball_mem_nhds y hω] with x hx
    rwa [← dist_eq_norm]
  filter_upwards [hnear, self_mem_nhdsWithin] with x h₁ h₂
  exact hbound x h₂ h₁

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
