module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Pass

/-!
# The field spin_difference

The first difference in the position of one of two distant spins gains
the ratio of the step to the distance. For steps comparable with the
distance the plain bound of the two values is enough.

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
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {F : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ : ℝ} {a b : ℕ}
  {η θ D : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

theorem pair_value (ν : ProbabilityMeasure (SpinConfiguration 2)) (z : Spacing → Spacing)
    (a b : ℕ) (r h : ℕ → ℕ) (x y : Point 2) :
    functional ν z a b r h (Functional.spinAt 0 x + Functional.spinAt 1 y) =
      value ν a b r h fun j => placed r x (fun j => slot z (r j) (.inl 0)) j *
        placed r y (fun j => slot z (r j) (.inl 1)) j := by
  rw [functional_add]
  simp only [placed_spin]

/-- The bound of the field, with the power of two spins equal to twice θ. -/
theorem Extremal.spin_difference (he : Extremal ν a b η r h A)
    (hν : IsFreeBoundaryState betaChi ν) (ht : BoundedTwist) (hθ : 0 ≤ θ) (hD₀ : 0 < D)
    (hD : SpinProfile z θ D) : ∃ C d₀ : ℝ, 0 < C ∧ 1 ≤ d₀ ∧
      ∀ (x y v : Point 2) (R d : ℝ), d₀ ≤ d → ‖x‖ ≤ R → ‖y‖ ≤ R → d ≤ dist x y → 2 * ‖v‖ ≤ d →
        |functional ν z a b r h (Functional.spinAt 0 x + Functional.spinAt 1 (y + v)) -
          functional ν z a b r h (Functional.spinAt 0 x + Functional.spinAt 1 y)| ≤
            C * R ^ 2 * (max 1 ‖v‖ / d) * d ^ (-(2 * θ)) := by
  obtain ⟨B₀, hB₀, hb₀⟩ := he.two_blocks hν ht hθ hθ
  obtain ⟨B₁, hB₁, hb₁⟩ := he.two_blocks hν ht hθ (by linarith only [hθ] : 0 ≤ 1 + θ)
  obtain ⟨E, c, hE, hc, hs⟩ := step_fades hν ht he.radii hD₀ hD
  have hspin (i : Fin 2) := spin_fades he.radii hD i
  let k := 160 * c
  have hk : 160 ≤ k := by linarith only [hc]
  have hk₀ : 0 < k := by linarith only [hk]
  let G := B₀ * (D * D) * (4 * 2 ^ (2 * θ))
  have hG : 0 < G := by positivity
  refine ⟨max (B₁ * (D * E)) (2 * G * k), 320, lt_max_of_lt_left (by positivity),
    by norm_num, ?_⟩
  intro x y v R d hd hx hy hxy hv
  have hd₀ : 0 < d := by linarith only [hd]
  have hR : 0 ≤ R := (norm_nonneg x).trans hx
  let H := max 1 ‖v‖
  have hH : 1 ≤ H := le_max_left _ _
  have hH₀ : 0 < H := by linarith only [hH]
  have hdR : d ≤ 2 * R := by
    have := dist_le_norm_add_norm x y
    linarith only [this, hx, hy, hxy]
  -- the plain bound at a comparable distance
  have hplain (q : Point 2) (hq : ‖q‖ ≤ 2 * R) (hxq : d / 2 ≤ dist x q) :
      |functional ν z a b r h (Functional.spinAt 0 x + Functional.spinAt 1 q)| ≤
        G * R ^ 2 * d ^ (-(2 * θ)) := by
    rw [pair_value]
    have h := (hb₀ _ _ D D 1 1 hD₀.le hD₀.le (hspin 0) (hspin 1) x q (2 * R) (d / 2)
      (by linarith only [hd]) (by linarith only [hd]) (by linarith only [hd])
      (by linarith only [hx, hR]) hq hxq).2
    refine h.trans_eq ?_
    rw [Real.div_rpow hd₀.le (by norm_num), show -(θ + θ) = -(2 * θ) by ring,
      Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2) (2 * θ)]
    unfold G
    field_simp
    ring
  rcases le_or_gt (k * H) d with hcase | hcase
  · let u (j : ℕ) := cell (mesh (r j)) (y + v) - cell (mesh (r j)) y
    have hu : ∀ᶠ j in atTop, ‖u j‖ ≤ 3 * H * r j := by
      filter_upwards [he.radii.eventually_gt_atTop 0] with j hj
      have e₁ := cell_close hj (y + v)
      have e₂ := cell_close hj y
      have e₃ : real (u j) = (real (cell (mesh (r j)) (y + v)) - (r j : ℝ) • (y + v)) -
          (real (cell (mesh (r j)) y) - (r j : ℝ) • y) + (r j : ℝ) • v := by
        change real (cell (mesh (r j)) (y + v) - cell (mesh (r j)) y) = _
        rw [real_sub, smul_add]
        abel
      have e₄ := (norm_add_le ((real (cell (mesh (r j)) (y + v)) - (r j : ℝ) • (y + v)) -
        (real (cell (mesh (r j)) y) - (r j : ℝ) • y)) ((r j : ℝ) • v)).trans
          (add_le_add_left (norm_sub_le _ _) _)
      rw [← e₃, real_norm, norm_smul, Real.norm_natCast] at e₄
      have e₅ := mul_le_mul_of_nonneg_left (le_max_right 1 ‖v‖) (Nat.cast_nonneg (α := ℝ) (r j))
      have e₆ : (1 : ℝ) ≤ r j := by exact_mod_cast hj
      have e₇ := mul_le_mul_of_nonneg_right hH (Nat.cast_nonneg (α := ℝ) (r j))
      change (r j : ℝ) * ‖v‖ ≤ r j * H at e₅
      nlinarith only [e₁, e₂, e₄, e₅, e₆, e₇]
    have hstep := hs 1 H u hH hu
    have h160 : 160 * (c * H) ≤ d := le_trans (le_of_eq (by ring)) hcase
    obtain ⟨ht₁, hval⟩ := hb₁ _ _ D (E * H) 1 (c * H) hD₀.le (by positivity) (hspin 0) hstep
      x y R d (by linarith only [hd]) (by linarith only [hd]) h160 hx hy hxy
    have hyv : ‖y + v‖ ≤ 2 * R := by
      have := norm_add_le y v
      linarith only [this, hy, hv, hdR]
    have hxyv : d / 2 ≤ dist x (y + v) := by
      have h₁ := dist_triangle x (y + v) y
      rw [dist_eq_norm (y + v), add_sub_cancel_left] at h₁
      linarith only [h₁, hxy, hv]
    have t₁ := (hb₀ _ _ D D 1 1 hD₀.le hD₀.le (hspin 0) (hspin 1) x (y + v) (2 * R) (d / 2)
      (by linarith only [hd]) (by linarith only [hd]) (by linarith only [hd])
      (by linarith only [hx, hR]) hyv hxyv).1
    have t₀ := (hb₀ _ _ D D 1 1 hD₀.le hD₀.le (hspin 0) (hspin 1) x y R d
      (by linarith only [hd]) (by linarith only [hd]) (by linarith only [hd]) hx hy hxy).1
    have hlim : value ν a b r h (fun j => placed r x (fun j => slot z (r j) (.inl 0)) j *
        placed r y (fun j => step (u j) (slot z (r j) (.inl 1))) j) =
        functional ν z a b r h (Functional.spinAt 0 x + Functional.spinAt 1 (y + v)) -
          functional ν z a b r h (Functional.spinAt 0 x + Functional.spinAt 1 y) := by
      rw [pair_value, pair_value]
      refine tendsto_nhds_unique (he.tends hν ht ht₁)
        (((he.tends hν ht t₁).sub (he.tends hν ht t₀)).congr' ?_)
      obtain ⟨_, _, _, w₁⟩ := t₁
      obtain ⟨_, _, _, w₀⟩ := t₀
      filter_upwards [hyper_le w₁.bounded, hyper_le w₀.bounded] with j b₁ b₀
      have hsub := ratio_sub ν a b r h b₁ b₀ j
      refine hsub.symm.trans ?_
      have hst : placed r y (fun j => step (u j) (slot z (r j) (.inl 1))) j =
          placed r (y + v) (fun j => slot z (r j) (.inl 1)) j -
            placed r y (fun j => slot z (r j) (.inl 1)) j :=
        placed_step r y (y + v) (fun j => slot z (r j) (.inl 1)) j
      change _ = ratio ν a b r h (fun _ => placed r x (fun j => slot z (r j) (.inl 0)) j *
        placed r y (fun j => step (u j) (slot z (r j) (.inl 1))) j) j
      rw [hst, mul_sub]
    rw [← hlim]
    refine hval.trans ?_
    have hpow : d ^ (-(θ + (1 + θ))) = d⁻¹ * d ^ (-(2 * θ)) := by
      rw [← Real.rpow_neg_one d, ← Real.rpow_add hd₀]
      congr 1
      ring
    rw [hpow]
    calc
      _ = B₁ * (D * E) * R ^ 2 * (H / d) * d ^ (-(2 * θ)) := by ring
      _ ≤ _ := by
        have := le_max_left (B₁ * (D * E)) (2 * G * k)
        gcongr
  · have h₁ := hplain y (by linarith only [hy, hR]) (by linarith only [hxy, hd₀])
    have h₂ := hplain (y + v) (by
      have := norm_add_le y v
      linarith only [this, hy, hv, hdR]) (by
      have h₁ := dist_triangle x (y + v) y
      rw [dist_eq_norm (y + v), add_sub_cancel_left] at h₁
      linarith only [h₁, hxy, hv])
    have hlow : 1 ≤ k * (H / d) := by
      rw [← mul_div_assoc, one_le_div hd₀]
      exact hcase.le
    refine (abs_sub _ _).trans ((add_le_add h₂ h₁).trans ?_)
    calc
      _ = 2 * G * R ^ 2 * d ^ (-(2 * θ)) * 1 := by ring
      _ ≤ 2 * G * R ^ 2 * d ^ (-(2 * θ)) * (k * (H / d)) :=
        mul_le_mul_of_nonneg_left hlow (by positivity)
      _ = 2 * G * k * R ^ 2 * (H / d) * d ^ (-(2 * θ)) := by ring
      _ ≤ _ := by
        have := le_max_right (B₁ * (D * E)) (2 * G * k)
        gcongr

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
