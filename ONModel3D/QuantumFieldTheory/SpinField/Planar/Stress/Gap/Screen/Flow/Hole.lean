module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Screen.Positive.Exterior.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Reflection.Hole.Graph
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Thin

/-!
# A quadratic small-hole comparison for remote events in translated cubes
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow

open Critical NonGaussian Filter MeasureTheory QFTInfra.Foundation
open scoped Topology


open Construction Construction.WallGate Construction.WallGate.Angle
open StatisticalMechanics
open Positive.Exterior

theorem move_cancel (x : Site) (D : Finset Site) : move (-x) (move x D) = D := by
  ext z
  simpa only [neg_add_cancel_left] using ((mem_move (Λ := move x D) (-x) (x + z)).trans (mem_move x z))

theorem event_hole (hm : Thin.SmallCross) {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/4) :
    ∃ M : ℕ, 1 ≤ M ∧ ∀ R L : ℕ, M * (4*L+1) < R →
      ∀ (D S : Finset Site) (x : Site), x ∈ D → S ⊆ D →
      (∀ y ∈ S, (R:ℝ) ≤ ‖y-x‖) →
      ∀ H : Observable, Continuous H → DependsOn H (S : Set Site) →
      (∀ σ, 0 ≤ H σ) → (∀ σ, H σ ≤ 1) →
        (∫ σ, H σ ∂(Report.freeLaw (outer D x L)).toMeasure) ≤
          (∫ σ, H σ ∂(Report.freeLaw D).toMeasure) + 8*η^2 * ((4*(L:ℝ)+1)/R) := by
  obtain ⟨M,hM,h⟩ := hm η hη
  refine ⟨M,hM,?_⟩
  intro R L hr D S x hx hs hfar H hc hH h₀ h₁
  let Ω := move (-x) D
  let T := move (-x) S
  have ht : T ⊆ Ω := Finset.map_subset_map.mpr hs
  have hp : 4*L+1 < R := (Nat.le_mul_of_pos_left _ hM).trans_lt hr
  have hp' : (↑(4*L+1 : ℕ) : ℝ) < R := by exact_mod_cast hp
  have hn (z) (hz : z ∈ T) : (R:ℝ) ≤ ‖z‖ := by
    have hy : x+z ∈ S := (mem_move (-x) _).mp (by simpa using hz)
    simpa only [add_sub_cancel_left] using hfar (x+z) hy
  have hd : Disjoint T (box (4*L+1)) :=
    Finset.disjoint_left.mpr fun z hz hz' => hp'.not_ge ((hn z hz).trans (mem_box_norm.mp hz'))
  have hb := h (4*L+1) R (by omega) hr.le 0 Ω (box (4*L+1)) T
    (fun z hz => by rw [sub_zero]; exact mem_box_norm.mp hz)
    (fun z hz => by rw [sub_zero]; exact hn _ hz)
  have hpR : (0:ℝ) < R := lt_of_le_of_lt (by positivity) hp'
  have he : η * Real.sqrt ((↑(4*L+1 : ℕ) : ℝ)/R) ≤ 1/4 :=
    (mul_le_of_le_one_right hη.le (Real.sqrt_le_one.mpr
      ((div_le_one (by positivity)).mpr hp'.le))).trans hη'
  let F : Observable := fun σ => 1-H σ
  have hfc : Continuous F := continuous_const.sub hc
  have hf : DependsOn F (S : Set Site) := fun _ _ eq => congrArg (1 - ·) (hH eq)
  let o : ↥Ω := ⟨-x+x, (mem_move (-x) _).mpr hx⟩
  have hl := Hole.kept_comparison o ht hd (uniformCross_swap hb) he
    (hfc.comp (continuous_shift (-x))) (fun _ => sub_nonneg.mpr (h₁ _)) (shift_dependsOn hf (-x))
  have hΩ : Ω \ box (4*L) = move (-x) (outer D x L) := by
    rw [outer, move, Finset.map_sdiff]
    exact congrArg (Ω \ ·) (move_cancel x _).symm
  rw [hΩ] at hl
  simp only [Function.comp_apply, Ω, shifted_integral hfc.measurable] at hl
  have hF (P : ProbabilityMeasure (SpinConfiguration 2)) :
      (∫ σ, F σ ∂P.toMeasure) = 1 - ∫ σ, H σ ∂P.toMeasure := by
    rw [show F = fun σ => 1 - H σ by rfl, integral_sub (integrable_const _)
      (hc.integrable_of_hasCompactSupport (.of_compactSpace _)), integral_const,
      probReal_univ, one_smul]
  change (∫ σ, F σ ∂(Report.freeLaw D).toMeasure) ≤
    _ * ∫ σ, F σ ∂(Report.freeLaw (outer D x L)).toMeasure at hl
  rw [hF, hF, mul_pow η, Real.sq_sqrt (by positivity)] at hl
  push_cast at hl
  have hh : 0 ≤ ∫ σ, H σ ∂(Report.freeLaw (outer D x L)).toMeasure := integral_nonneg h₀
  linarith only [hl, mul_nonneg (by positivity :
    0 ≤ 8 * η^2 * ((4*(L:ℝ)+1)/R)) hh]


end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Screen.Flow
end
