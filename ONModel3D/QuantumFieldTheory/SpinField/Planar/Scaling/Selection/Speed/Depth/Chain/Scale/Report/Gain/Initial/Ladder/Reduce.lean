module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Ladder.Wide
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Result
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Block.Scale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The local comparison of a wide cell for one set of pinned cells. In
the mean over the free box and the near letters it is exponentially small
in the number of narrow cells per wide cell. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder

open MeasureTheory ProbabilityTheory StatisticalMechanics NonGaussian
open Stress.Fixed Stress.Fixed.Construction Stress.Fixed.Construction.Mesh.Root
open Stress.Fixed.Construction.Posterior (likelihood)
open Stress.Fixed.Gap.Report (Test)
open Block (tile region ball center width index pinsets pinned localGap)
open Carrier (resample resample_fixed resample_tower resample_test)
open Recovery.Layer.Band (domain)
open Recovery.Layer.Band.Tree (combine width_combine index_iff grouped)
open Recovery.Letter (Sensor Word)
open Recovery.Letter.Change (free)
open Recovery.Letter.Sensor (LocalWord pad)
open scoped Classical ProbabilityTheory
local notation "Ω" => SpinConfiguration 2

variable {A : Type} [Fintype A] {c v : Site} {l g : ℕ}

private theorem pair_bound (P : Sensor A c l) (y : Word A (combine 3 g)) {J : Finset Site}
    {Z : Ω → ℝ} {B : ℝ} (hZ : Test Z B)
    (h : ∀ σ τ : Ω, (∀ i, index (center c l (width g • v)) l i ∈ move 0 (domain (combine 3 g)) →
      index (center c l (width g • v)) l i ∉ opened v g J → τ i = σ i) →
      ∀ f : Ω → ℝ, Test f 1 →
        DependsOn f (region (center c l (width g • v)) l (move 0 (box g)) : Set Site) →
        |(∫ ξ, f ξ ∂(resample (moved P (width g • v)) y
            (move 0 (domain (combine 3 g)) ∩ opened v g J) σ).toMeasure) -
          ∫ ξ, f ξ ∂(resample (moved P (width g • v)) y
            (move 0 (domain (combine 3 g)) ∩ opened v g J) τ).toMeasure| ≤ Z σ + Z τ)
    (σ τ : Ω) (hs : ∀ x ∈ region c (combine g l) J, τ x = σ x) (f : Ω → ℝ) (hf : Test f 1)
    (hd : DependsOn f (tile c (combine g l) v : Set Site)) :
    |(∫ ξ, f ξ ∂(resample (moved P (width g • v)) y (opened v g J) σ).toMeasure) -
      ∫ ξ, f ξ ∂(resample (moved P (width g • v)) y (opened v g J) τ).toMeasure| ≤
        (∫ ξ, Z ξ ∂(resample (moved P (width g • v)) y (opened v g J) σ).toMeasure) +
          ∫ ξ, Z ξ ∂(resample (moved P (width g • v)) y (opened v g J) τ).toMeasure := by
  let Q := moved P (width g • v)
  let U := move 0 (domain (combine 3 g))
  let T := opened v g J
  let F (ξ : Ω) := ∫ η, f η ∂(resample Q y (U ∩ T) ξ).toMeasure
  have hF : Test F 1 := resample_test hf
  have ht (ζ : Ω) : (∫ ξ, F ξ ∂(resample Q y T ζ).toMeasure) =
      ∫ ξ, f ξ ∂(resample Q y T ζ).toMeasure := resample_tower Finset.inter_subset_right hf
  have hd' : DependsOn f (region (center c l (width g • v)) l (move 0 (box g)) : Set Site) := by
    rw [move_zero,Block.region_box,center_wide]
    exact hd
  rw [← ht σ,← ht τ]
  refine pair_mean hF hZ ?_
  filter_upwards [resample_fixed (P := Q) (y := y) (V := T) (σ := σ)] with ξ hξ
  filter_upwards [resample_fixed (P := Q) (y := y) (V := T) (σ := τ)] with η hη
  refine h ξ η (fun i hi hT => ?_) f hf hd'
  rw [hξ i hT,hη i hT]
  refine hs i (Block.mem_region.mpr ?_)
  rw [index_wide (v := v) (g := g) (l := l) i]
  by_contra hn
  refine hT (Finset.mem_filter.mpr ⟨?_,hn⟩)
  rw [move_zero] at hi
  exact Critical.Cut.box_subset (Nat.sub_le _ 4) hi

theorem wide_gap : ∃ δ C a : ℝ, 0 < δ ∧ 0 < C ∧ 0 < a ∧
    ∀ {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A] {c : Site} {l g : ℕ}
      (P : Sensor A c l), Everywhere P δ → 3 ≤ g → ∀ {n : ℕ} {v : Site},
      (∀ i ∈ move v (box 3), i ∈ box n) → ∀ J ∈ pinsets v, ∀ b : Word A g,
      (∑ w : LocalWord (Word A g) n v, ∫ σ,
        likelihood ((grouped P g).restricted (pad b w) v) 0 σ *
          localGap c (combine g l) ((grouped P g).restricted (pad b w) v)
            ((grouped P g).restricted_measurable (pad b w) v) 0 v J σ
              ∂(free c (combine g l) v).toMeasure) ≤
        2 * (C * (1+((combine 3 g : ℕ):ℝ))^2 *
          Real.exp (-(a*(((combine 3 g : ℕ):ℝ)-g)))) := by
  obtain ⟨ε,C,a,hε,hC,ha,hres⟩ := reserve
  obtain ⟨δ,hδ,hrare⟩ := rare_volume Current.bounded_twist hε
  refine ⟨δ,C,a,hδ,hC,ha,?_⟩
  intro A _ _ _ c l g P hP hg n v hn J hJ b
  let Q := moved P (width g • v)
  let μ := freeVolume (wideBox c l g v)
  obtain ⟨ρ,hρ,hr⟩ := exists_record Q μ (combine 3 g)
  have h4 : 4 ≤ combine 3 g := by unfold combine width; omega
  have hsmall : Q.Small (combine 3 g) (move 0 (domain (combine 3 g))) δ := by
    rw [move_zero]
    exact (hP.moved (width g • v)) _ h4
  have hR := hrare hr hsmall fun i hi => wide_boxes hi
  obtain ⟨Z,⟨B,hB⟩,_,hmean,hpair⟩ := hres (ν := μ) (P := Q) (ρ := ρ) (v := 0) (m := g)
    (n := combine 3 g) (by unfold combine width; omega) wide_region hR (opened v g J)
    (center_opened hJ)
  have hZ (y : Word A (combine 3 g)) : Test (fun σ => Z (y,σ)) B := hB.comp measurable_prodMk_left
  have hone (w : LocalWord (Word A g) n v) : (∫ σ,
      likelihood ((grouped P g).restricted (pad b w) v) 0 σ *
        localGap c (combine g l) ((grouped P g).restricted (pad b w) v)
          ((grouped P g).restricted_measurable (pad b w) v) 0 v J σ
            ∂(free c (combine g l) v).toMeasure) ≤
      2 * ∫ σ, Q.weight (nearWord hn w) σ * Z (nearWord hn w,σ) ∂μ.toMeasure := by
    refine (localGap_le _ (hZ (nearWord hn w)) fun σ τ hs f hf hd => ?_).trans_eq ?_
    · simp only [pinned_resample P hn b w J]
      exact pair_bound P _ (hZ _) (fun σ τ he f hf hd => hpair _ σ τ he f hf hd) σ τ hs f hf hd
    · refine congrArg (2 * ·) (integral_congr_ae (ae_of_all _ fun σ => ?_))
      change Z (nearWord hn w,σ) * likelihood ((grouped P g).restricted (pad b w) v) 0 σ = _
      rw [nearWord_weight P hn b w,mul_comm]
  refine (Finset.sum_le_sum fun w _ => hone w).trans ?_
  rw [← Finset.mul_sum,(nearWord hn).sum_comp fun y => ∫ σ, Q.weight y σ * Z (y,σ) ∂μ.toMeasure,
    ← record_integral hr hB]
  exact mul_le_mul_of_nonneg_left hmean zero_le_two

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Ladder
