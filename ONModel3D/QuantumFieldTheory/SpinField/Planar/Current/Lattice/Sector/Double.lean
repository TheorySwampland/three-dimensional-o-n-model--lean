module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector.Continuous

/-!
# Two blocks at distant points

The functional of a product of two blocks at the cells of two points is
bounded by the sum of their powers of the distance, with the square of
the distance from the mirror. The constant depends on the two powers only.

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

open QFTInfra.Foundation
open Stress.Fixed.Construction.Response (mesh)
open Scaling.Collision (cell)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {a b : ℕ}
  {η : ℝ} {r h : ℕ → ℕ} {A : ℕ → ℝ}

/-- One block at the cell of a point. -/
def placed (r : ℕ → ℕ) (p : Point 2) (X : ℕ → Observable) (j : ℕ) : Observable :=
  shift (cell (mesh (r j)) p) (X j)

theorem Extremal.two_blocks (he : Extremal ν a b η r h A) (hν : IsFreeBoundaryState betaChi ν)
    (ht : BoundedTwist) {g₀ g₁ : ℝ} (h₀ : 0 ≤ g₀) (h₁ : 0 ≤ g₁) :
    ∃ C : ℝ, 0 < C ∧ ∀ (X₀ X₁ : ℕ → Observable) (D₀ D₁ d₀ d₁ : ℝ), 0 ≤ D₀ → 0 ≤ D₁ →
      Fades r g₀ D₀ d₀ X₀ → Fades r g₁ D₁ d₁ X₁ → ∀ (p q : Point 2) (R d : ℝ), 4 ≤ d →
        160 * d₀ ≤ d → 160 * d₁ ≤ d → ‖p‖ ≤ R → ‖q‖ ≤ R → d ≤ dist p q →
          Tame r (fun j => placed r p X₀ j * placed r q X₁ j) ∧
          |value ν a b r h fun j => placed r p X₀ j * placed r q X₁ j| ≤
            C * R ^ 2 * (D₀ * D₁) * d ^ (-(g₀ + g₁)) := by
  obtain ⟨B, hB, hb⟩ := he.value_bound hν ht
  obtain ⟨P, hP, hc⟩ := WallGate.heatedPinning ht
  refine ⟨B * 144 * (P ^ 2 * (160 ^ g₀ * 160 ^ g₁)), by positivity, ?_⟩
  intro X₀ X₁ D₀ D₁ d₀ d₁ hD₀ hD₁ hX₀ hX₁ p q R d hd e₀ e₁ hp hq hpq
  let X : Fin 2 → ℕ → Observable := ![X₀, X₁]
  let x : Fin 2 → ℕ → Site := ![fun j => cell (mesh (r j)) p, fun j => cell (mesh (r j)) q]
  have hpos := he.radii.eventually_gt_atTop 0
  have hdR : d ≤ 2 * R := by
    have := (dist_le_norm_add_norm p q)
    linarith only [this, hp, hq, hpq]
  have hd₀ : 0 < d := by linarith only [hd]
  have hnorm (u : Point 2) (hu : ‖u‖ ≤ R) :
      ∀ᶠ j in atTop, ‖cell (mesh (r j)) u‖ ≤ (R + 1) * r j := by
    filter_upwards [hpos] with j hj
    have h₁ := cell_norm hj u
    have h₂ := mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α := ℝ) (r j))
    have h₃ : (1 : ℝ) ≤ r j := by exact_mod_cast hj
    linarith only [h₁, h₂, h₃]
  have hsep : ∀ᶠ j in atTop, d / 2 * r j ≤ dist (cell (mesh (r j)) p) (cell (mesh (r j)) q) := by
    filter_upwards [hpos] with j hj
    have h₁ := cell_dist hj p q
    have h₂ := mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg (α := ℝ) (r j))
    have h₃ : (1 : ℝ) ≤ r j := by exact_mod_cast hj
    nlinarith only [h₁, h₂, h₃, hd]
  have hw := blocks_within (m := 2) (δ := d / 2) (R := R + 1) (X := X) (x := x)
    (g := ![g₀, g₁]) (D := ![D₀, D₁]) (d := ![d₀, d₁]) hP
    (fun n hn => (hc betaChi Threshold.betaChi_pos.le le_rfl n hn).1) he.radii
    (fun i => by fin_cases i; exacts [hX₀, hX₁])
    (fun i => by fin_cases i; exacts [h₀, h₁])
    (fun i => by fin_cases i; exacts [hD₀, hD₁]) (by linarith only [hd])
    (fun i => by
      fin_cases i
      · change 80 * d₀ ≤ d / 2
        linarith only [e₀]
      · change 80 * d₁ ≤ d / 2
        linarith only [e₁])
    (by linarith only [hd, hdR])
    (fun i => by fin_cases i; exacts [hnorm p hp, hnorm q hq])
    (fun i k hik => by
      fin_cases i <;> fin_cases k
      · exact (hik rfl).elim
      · exact hsep
      · filter_upwards [hsep] with j hj
        rw [dist_comm]
        exact hj
      · exact (hik rfl).elim)
  have hform : blocks X x = fun j => placed r p X₀ j * placed r q X₁ j := by
    funext j
    rw [blocks_apply, Fin.prod_univ_two]
    rfl
  rw [hform] at hw
  refine ⟨⟨_, _, _, hw⟩, (hb _ _ _ _ hw).trans ?_⟩
  rw [Fin.prod_univ_two]
  change B * (4 * (R + 1 + d / 2)) ^ 2 * (P ^ 2 * (D₀ * (80 / (d / 2)) ^ g₀ *
    (D₁ * (80 / (d / 2)) ^ g₁))) ≤ _
  have hrat : 80 / (d / 2) = 160 * d⁻¹ := by
    field_simp
    norm_num
  have hpw (g : ℝ) : (160 * d⁻¹) ^ g = 160 ^ g * d ^ (-g) := by
    rw [Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hd₀.le, Real.rpow_neg hd₀.le]
  have hR : (4 * (R + 1 + d / 2)) ^ 2 ≤ 144 * R ^ 2 := by
    have h₁ : R + 1 + d / 2 ≤ 3 * R := by linarith only [hd, hdR]
    have h₂ : 0 ≤ R + 1 + d / 2 := by linarith only [hd, hdR]
    calc
      _ ≤ (4 * (3 * R)) ^ 2 := by gcongr
      _ = _ := by ring
  rw [hrat, hpw, hpw]
  calc
    _ ≤ B * (144 * R ^ 2) * (P ^ 2 * (D₀ * (160 ^ g₀ * d ^ (-g₀)) *
        (D₁ * (160 ^ g₁ * d ^ (-g₁))))) := by gcongr
    _ = B * 144 * (P ^ 2 * (160 ^ g₀ * 160 ^ g₁)) * R ^ 2 * (D₀ * D₁) *
        (d ^ (-g₀) * d ^ (-g₁)) := by ring
    _ = _ := by
      rw [← Real.rpow_add hd₀]
      congr 2
      ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Lattice.Sector
end
