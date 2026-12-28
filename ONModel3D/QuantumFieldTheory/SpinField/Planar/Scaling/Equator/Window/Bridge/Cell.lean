module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Box
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Local
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Bridge.Arrival.Region
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Window.Point

/-! Comparison for the two actual side bands of a finite free
graph. The hitting fraction is normalized by the full two-point
function, independently of the finite volume. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open NonGaussian (betaChi)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites)
open StatisticalMechanics.LayerBridge.Capacity (splice)
open Thermal.Dose (arm)
open Window.Prediction (Profile)
variable {Λ S J : Finset Site} {c x : Site} {β C ν E : ℝ} {G : ℕ → ℝ}
    {r m : ℕ} {K : Type} [Fintype K]
open NonGaussian.Bridge.Prediction (mem_observedSites)
open Critical (pointDecayConstant pointDecayConstant_pos)
open NonGaussian (boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)

theorem band_cover (g : Ramp.Gap c r J) : g.band ⊆ move c (box (2*r)) := by
  intro z hz
  have hl := (in_ball (zero_le_one.trans (g.one.trans g.lt.le))).mp (mem_sdiff.mp hz).1
  rw [in_cube,Nat.cast_mul,Nat.cast_ofNat]
  exact hl.trans (mul_le_mul_of_nonneg_right g.two (by positivity))

theorem separated_response {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (hr : 1 ≤ r) (hg : boxSum μ r ≤ ((r:ℝ)+1)^3 * G r^2)
    (hm : 2 ≤ m) (hc : pointDecayConstant ≤ m) (z : Site)
    (hz : (r:ℝ) ≤ m * ‖z‖) :
    twoPoint μ z ≤ 256 * expense C m ^ 2 * (G r)^2 := by
  have hi := NonGaussian.Threshold.twoPoint_le_density hμ (show 0 < r from hr)
    (show 0 < m by omega) hz
  have ht : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hv : NonGaussian.Threshold.boxDensity μ r ≤ 8 * (G r)^2 := by
    rw [NonGaussian.Threshold.boxDensity,div_le_iff₀ (by positivity)]
    refine hg.trans ?_
    have he := pow_le_pow_left₀ (by positivity : 0 ≤ (r:ℝ)+1)
      (show (r:ℝ)+1 ≤ 2*r by linarith only [ht]) 3
    exact (mul_le_mul_of_nonneg_right he (sq_nonneg _)).trans_eq (by ring)
  have hu : 1 ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have he : (m:ℝ)^6 ≤ expense C m := by
    have hp : 1 ≤ 4*C*C := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (by norm_num) h.one) h.one
    exact (pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ m) (show (m:ℝ) ≤ 2*m by linarith) 6).trans
      (le_mul_of_one_le_left (by positivity) (one_le_pow₀ hp))
  have hb : pointDecayConstant * (m:ℝ)^3 ≤ expense C m ^ 2 := by
    refine (mul_le_mul_of_nonneg_right hc (pow_nonneg (Nat.cast_nonneg _) 3)).trans ?_
    rw [← pow_succ']
    exact (pow_le_pow_right₀ hu (show 3+1 ≤ 6 by decide)).trans
      (he.trans (le_self_pow₀ (expense_one h.one hm) (by decide)))
  refine hi.trans ?_
  have hp := pointDecayConstant_pos
  refine (mul_le_mul_of_nonneg_left hv (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (by nlinarith only [hb,sq_nonneg (expense C m)]) (sq_nonneg _)

theorem lattice_second {μ : MeasureTheory.ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t : ℕ, arm betaChi (box t) 0 ≤ G t)
    (g : Ramp.Gap c r J) {N H : ℝ} (hN : 1 ≤ N)
    (hw : 1 / g.width ≤ N) (hr : 8*N ≤ r) (hm : 16*N ≤ m) (hc : pointDecayConstant ≤ m)
    (hg : boxSum μ r ≤ ((r:ℝ)+1)^3 * G r^2)
    (hv : move c (box (4*r)) ⊆ Λ)
    (A : Channel ↥Λ K) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hs : 2 * E * C^2 ≤ Window.Prediction.Profile.tolerance C ν * m)
    (hh : 1 ≤ H) (a b : ↥Λ) (hx : a.val ∈ g.left.band) (hy : b.val ∈ g.right.band)
    (i j : Fin 2) :
    A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ S) i j a b 2 ≤
      (256 * expense C m ^ 2) * (G r ^ 2)^2 * (H^25 * Channel.fraction
        (freeGraph betaChi_pos.le Λ) (observedSites Λ S) a b (twoPoint μ (b.val-a.val)) +
        2 * (root r S a.val * root r S b.val)^13 / H) := by
  have hr' : 1 ≤ r := by exact_mod_cast (show (1:ℝ) ≤ r by linarith only [hN,hr])
  have hm' : 2 ≤ m := by exact_mod_cast (show (2:ℝ) ≤ m by linarith only [hN,hm])
  have hX := root_one hr' S a.val
  have hY := root_one hr' S b.val
  have hR := NonGaussian.Bridge.response_le_twoPoint hμ le_rfl a b
  by_cases hs' : a ∈ observedSites Λ S ∨ b ∈ observedSites Λ S
  · have hz := (Channel.fraction_bounds _ (observedSites Λ S) a b hR).1
    simp only [Channel.moment, A.cov_zero _ _ _ _ i j hs', abs_zero, zero_pow (by decide : 2 ≠ 0),
      MeasureTheory.integral_zero]
    positivity
  have hax : a.val ∉ S := fun he => hs' (.inl ((mem_observedSites Λ S a).mpr he))
  have hby : b.val ∉ S := fun he => hs' (.inr ((mem_observedSites Λ S b).mpr he))
  let X := move a.val (box (room r m S a.val))
  let Y := move b.val (box (room r m S b.val))
  let D := outside Λ X Y
  have hxy := room_separation g S hN hr hm hw hx hy
  have ht : observedSites Λ S ⊆ D :=
    outside_subset (room_free hr' hm' hax) (room_free hr' hm' hby)
  have hd : Split (freeGraph betaChi_pos.le Λ) D (observedSites Λ X) :=
    split_cubes _ Λ (fun _ hu _ hv => apart hxy hu hv)
  have huh : a ∈ observedSites Λ X := (mem_observedSites ..).mpr (center_mem ..)
  have hw' : b ∉ observedSites Λ X := fun h => by
    have hh' := apart hxy ((mem_observedSites ..).mp h) (center_mem ..)
    exact hh'.not_ge (by rw [dist_self]; exact zero_le_one)
  have hz : (r:ℝ) ≤ m * ‖b.val - a.val‖ := by
    have hm' : 2*N ≤ m := by linarith only [hm,hN]
    rw [← dist_eq_norm,dist_comm]
    exact ((div_le_iff₀' (by positivity : 0 < 2*N)).mp (wings g hN hw hx hy)).trans
      (mul_le_mul_of_nonneg_right hm' dist_nonneg)
  have hb : betaChi ∈ Set.Icc 0 betaChi := ⟨betaChi_pos.le,le_rfl⟩
  refine A.observed_bound _ _ ht hd huh hw' (sq_pos_of_pos (h.pos r))
    (expense_one h.one hm') hX hY hh hR (separated_response hμ h hr' hg hm' hc _ hz) ?_ ?_
  · exact A.room_estimate hb h ha D hA hE he hr' hm' hs hax
      (band_cover g.left hx) hv (fun _ hz => (mem_filter.mp hz).2.1) i
  exact A.room_estimate hb h ha D hA hE he hr' hm' hs hby
    (band_cover g.right hy) hv (fun _ hz => (mem_filter.mp hz).2.2) j

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge
