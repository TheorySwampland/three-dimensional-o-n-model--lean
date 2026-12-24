module

public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Turn
public import ONModel3D.StatisticalMechanics.Stiffness.Pair.Cut
import Mathlib.Tactic.Linarith

/-! The prediction by each single set of a rough cut has a slope along a
macroscopic wave which is close to the constant of the plane prediction,
continuity/scalar-variance/slice.md (3). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair

open Filter MeasureTheory
open CenterPlane (observed observed_le)
open Cut (extent inset predict IsMixture)
open Mark (Axes)
open Markov (given level)
open Orbit
open QuantumFieldTheory.SpinField.Critical (RealTest)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {X Y : Spin N} {F : ℕ → SpinConfiguration N → ℝ} {ℓ : RealTest → ℝ}
  {w : ℝ → ℕ → Finset Site → ℝ} {C₀ : ℝ}

/-- A function Z is close to the constant c, and it is almost surely the derivative
of G along the wave. -/
structure IsSlope (E : Axes N) (ν : ProbabilityMeasure (SpinConfiguration N)) (b : RealTest) (R : ℕ)
    (G Z : SpinConfiguration N → ℝ) (c a B : ℝ) : Prop where
  measurable : Measurable Z
  deriv : ∀ᵐ σ ∂ν.toMeasure, HasDerivAt (fun t => G (wave E b R t σ)) (Z σ) 0
  square : Integrable (fun σ => (Z σ - c) ^ 2) ν.toMeasure
  mean : ∫ σ, |Z σ - c| ∂ν.toMeasure ≤ a
  second : ∫ σ, (Z σ - c) ^ 2 ∂ν.toMeasure ≤ B

/-- The slopes of all predictions of a family of rough cuts. -/
theorem exists_isSlope (hβ : 0 < β) (hν : IsPhase β ν) (hE : IsFrame E X Y) (hr : Rigid E ν F ℓ)
    (hF : ∃ K, ∀ᶠ R in atTop, ∫ σ, F R σ ^ 4 ∂ν.toMeasure ≤ K)
    (hl : ∀ᶠ R in atTop, DependsOn (F R) {x | x 0 < 0})
    (hw : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, IsMixture (extent R) (inset ε R) (w ε R))
    (hc : ∀ ε ∈ Set.Ioo (0:ℝ) (1/4), ∀ᶠ R in atTop, ∀ S, w ε R S ≠ 0 →
      ∫ σ, (predict β ν S (F R) σ - plane ν (F R) σ) ^ 2 ∂ν.toMeasure ≤ C₀ * ε)
    {b : RealTest} (hb : HasCompactSupport (⇑b)) : ∃ C : ℝ, 0 ≤ C ∧ ∀ ε ∈ Set.Ioo (0:ℝ) (1/4),
      ∀ᶠ R in atTop, ∀ S, w ε R S ≠ 0 →
        ∃ Z, IsSlope E ν b R (predict β ν S (F R)) Z (ℓ b) (C * ε ^ (1/4 : ℝ)) C := by
  obtain ⟨T, H, X₁, Y₁, W₁, U₁, D, D', C₁, K₁, M₁, hm, hev, hlim⟩ := hr b hb
  obtain ⟨C₂, M₂, hU⟩ := exists_total hβ hν (planeRotation_skew X Y) b hb
  obtain ⟨K₂, hK₂⟩ := hF
  let C := max C₁ C₂
  let M (r : ℝ) := max (M₁ r) (M₂ r)
  let K := max (max K₁ K₂) |ℓ b|
  let e := excessMoment C K M
  let J := K₂ + 24 * M₂ 1
  let A := max (2 * e + 2 * C₀ + 1) (slopeMoment K (ℓ b) 1 J)
  refine ⟨max A 0, le_max_right _ _, fun ε hε => ?_⟩
  have hε0 := hε.1
  let t := ε ^ (1/4 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hε0 _
  have ht1 : t ≤ 1 := Real.rpow_le_one hε0.le (by linarith [hε.2]) (by norm_num)
  have ht4 : t ^ 4 = ε := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hε0.le]
    norm_num
  filter_upwards [hev, hU, hK₂, hl, hw ε hε, hc ε hε, hlim.eventually (ge_mem_nhds (pow_pos ht 2))] with
    R h1 h2 h3 h4 h5 h6 h7 S hS
  obtain ⟨hturn, hread⟩ := h1
  obtain ⟨U, J₁, J₂, J₃, hreg, hst, hexp⟩ := h2
  have hT : T R = rotation (Ward.generator (planeRotation X Y) (planeRotation_skew X Y))
      (waveAngle b hb R) := turn_ext fun t σ => (hm R t σ).trans (move_wave hE hb R t σ).symm
  rw [← hT] at hreg hst
  have hFc : Continuous (F R) := hread.smooth.first.base
  have hd : DependsOn (F R) ((S : Set Site)ᶜ) := h4.mono (by
    intro x hx hxS
    exact absurd (Cut.rim_le_iff.mp (Cut.mem_outer.mp (h5.subset_outer hS hxS))).1 (not_le.mpr hx))
  have hpc : Continuous (predict β ν S (F R)) := Cut.continuous_predict hFc hd
  have hpe : predict β ν S (F R) =ᵐ[ν.toMeasure] cond (observed N S) ν.toMeasure (F R) :=
    (Cut.predict_ae hν.gibbs hFc hd).trans (cond_given _ hFc).symm
  have hq : plane ν (F R) =ᵐ[ν.toMeasure] cond (observed N (level 0 0)) ν.toMeasure (F R) :=
    (cond_given _ hFc).symm
  have hTS (t : ℝ) : Measurable[observed N S, observed N S] ((T R).move t) := by
    rw [hT]
    exact measurable_rotation _ _ _ t
  have hK4 : ∫ σ, F R σ ^ 4 ∂ν.toMeasure ≤ K := h3.trans ((le_max_right _ _).trans (le_max_left _ _))
  have hK1 : K₁ ≤ K := (le_max_left _ _).trans (le_max_left _ _)
  have hkey := integral_compare (m := observed N (level 0 0)) (m' := observed N S) (r := ℓ b)
    (observed_le N _) (observed_le N _) (regular_mono hturn.regular (le_max_left C₁ C₂))
    (regular_mono hreg (le_max_right C₁ C₂)) (M := M)
    (fun r hr => (hturn.moment r hr).trans (le_max_left _ _))
    (fun r hr => (hexp r hr).trans (le_max_right _ _)) (hread.mono hK1).smooth hK4
    (le_max_right _ _) hst hTS
    (fun t => by
      filter_upwards [hturn.balanced.transport (observed_le N _) hturn.measurable_move
        hturn.regular.first.base hread.balanced hFc t] with ω hω
      have hpos : 0 < ctilt (observed N (level 0 0)) ν.toMeasure (T R) (H R) (fun _ => 1) t ω :=
        Turn.tilt_pos hturn.regular.first.base t
      refine mul_right_cancel₀ hpos.ne' (hω.trans ?_)
      ring) ht ht1
  have hP : ∫ ω, (cond (observed N S) ν.toMeasure (F R) ω -
      cond (observed N (level 0 0)) ν.toMeasure (F R) ω) ^ 2 ∂ν.toMeasure ≤ C₀ * ε := by
    refine le_trans (le_of_eq (integral_congr_ae ?_)) (h6 S hS)
    filter_upwards [hpe, hq] with σ e1 e2
    rw [e1, e2]
  let Z := condSlope (observed N S) ν.toMeasure J₁ (F R) (D R)
  have hsm := (hread.mono hK1).smooth
  have hmom := condSlope_moment (m := observed N S) (ν := ν.toMeasure) (c := ℓ b) (J := J)
    (observed_le N _) hreg.first.slope hFc hsm.bound_first hsm.first.slope 1 (by
      have i1 : Integrable (fun σ => F R σ ^ 4) ν.toMeasure :=
        Turn.integrable_continuous (hFc.pow 4)
      have i2 : Integrable (fun σ => J₁ σ ^ 4) ν.toMeasure :=
        Turn.integrable_continuous (hreg.first.slope.pow 4)
      simp only [mul_one]
      rw [integral_add i1 i2]
      exact add_le_add h3 (integral_fourth_le hreg.first.slope (hexp 1 zero_le_one)))
  simp only [pow_one, sq_abs] at hmom
  refine ⟨Z, measurable_condSlope (observed_le N _) hreg.first.slope hFc hsm.first.slope, ?_, hmom.1,
    ?_, hmom.2.trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  · have h8 := ae_hasDerivAt (observed_le N _) hTS hst hreg.first hsm.first hpc hpe
    simp only [hm] at h8
    exact h8
  · have h8 : t * ∫ ω, |Z ω - ℓ b| ∂ν.toMeasure ≤ t * (t * (2 * e + 2 * C₀ + 1)) := by
      refine hkey.trans ?_
      have h9 : (t ^ 2)⁻¹ * (2 * ∫ ω, (cond (observed N S) ν.toMeasure (F R) ω -
          cond (observed N (level 0 0)) ν.toMeasure (F R) ω) ^ 2 ∂ν.toMeasure) ≤ 2 * C₀ * t ^ 2 := by
        rw [inv_mul_le_iff₀ (pow_pos ht 2)]
        rw [← ht4] at hP
        linarith
      have h10 : t * (t * (2 * e + 2 * C₀ + 1)) = t ^ 2 * (2 * e) + 2 * C₀ * t ^ 2 + t ^ 2 := by ring
      rw [h10]
      exact add_le_add (add_le_add le_rfl h9) h7
    refine (le_of_mul_le_mul_left h8 ht).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_left _ _)) ht.le

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Pair
end
