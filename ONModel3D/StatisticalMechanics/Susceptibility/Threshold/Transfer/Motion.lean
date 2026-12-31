module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer.Region
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Reverse.Norm
import all ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Regular.Path
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-! Telescope the scalar norm of a projected product in the small
magnetic box. The bound uses the volume-independent fourth moments
of the predicted differences, with neither wall moving along the path. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer

open Synchronous Projection QuantumFieldTheory.SpinField
open Planar.Scaling.Thermal
open Critical (mem_box_norm)
open Pairing (leg)
open Determinant (predict)
open Direction (moment)
open QFTInfra.LatticeMaximalCorrelation (exists_dist_eq_coord)
open scoped ENNReal

variable {ν : State} {s : ℕ} {v w : Site} {k : Fin 2} {R β M C : ℝ} {X : Reading}

private theorem slope (hg : IsGibbsState β ν) (hs : 16 ≤ s) (hv : ‖v‖ = (s:ℝ))
    (hR : 3*s ≤ R) (hx : DependsOn X (box (s/8) : Set Site))
    (hX : moment ν 8 (predict β (box (s/4-1)) X) ≤ M)
    (hY : ∀ u ∈ box (s/8), ∀ d : Fin 3, moment ν 4
      (predict β (move v (box (s/4-1))) (leg ν s (v + u + Pi.single d 1) k -
        leg ν s (v + u) k)) ≤ C / s)
    {u : Site} (hu : u ∈ box (s/8)) (d : Fin 3) :
    |Regular.delta d (fun x => D ν (X * (leg ν s x k - leg ν s v k)) R) (v+u)| ≤ M * (C/s) := by
  let Y := leg ν s (v + u + Pi.single d 1) k
  let Z := leg ν s (v + u) k
  let F (T : Reading) := P ν R (vec ν (X * (T - leg ν s v k)))
  have h₁ : ‖F Y - F Z‖ = D ν (X * (Y-Z)) R := by
    unfold F D
    rw [← map_sub,← map_sub,← mul_sub,sub_sub_sub_cancel_right]
  obtain ⟨ha,hb⟩ := inside_quarter (by omega) hv hR
  have h := product_norm hg ha hb (disjoint_quarter (by omega) hv)
    (support_quarter (by omega) hx) (leg_step_depends ν s v k hs hu d)
  have h₂ := (Reverse.moment_mono _ _ (by norm_num : (4:ℝ≥0∞) ≤ 8)).trans hX
  exact (abs_norm_sub_norm_le (F Y) (F Z)).trans (h₁.trans_le
    (h.trans (mul_le_mul h₂ (hY u hu d) ENNReal.toReal_nonneg
      (ENNReal.toReal_nonneg.trans hX))))

theorem motion (hg : IsGibbsState β ν) (hs : 16 ≤ s) (hv : ‖v‖ = (s:ℝ))
    (hw : ‖w-v‖ ≤ (s:ℝ)/1024) (hR : 3*s ≤ R) (hC : 0 ≤ C)
    (hx : DependsOn X (box (s/8) : Set Site))
    (hX : moment ν 8 (predict β (box (s/4-1)) X) ≤ M)
    (hY : ∀ u ∈ box (s/8), ∀ d : Fin 3, moment ν 4
      (predict β (move v (box (s/4-1))) (leg ν s (v + u + Pi.single d 1) k -
        leg ν s (v + u) k)) ≤ C / s) :
    D ν (X * (leg ν s v k - leg ν s w k)) R ≤ 3*M*C * (‖w-v‖ / s) := by
  obtain ⟨j,hj⟩ := exists_dist_eq_coord w v
  let r := ((w-v) j).natAbs
  have he : ‖w-v‖ = (r:ℝ) := by
    rw [← dist_eq_norm,hj,← Int.cast_sub,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
    rfl
  have hr : r ≤ s/8 := by
    rw [he,le_div_iff₀ (by norm_num)] at hw
    have h : r*1024 ≤ s := by exact_mod_cast hw
    omega
  let g (x : Site) := D ν (X*(leg ν s x k-leg ν s v k)) R
  have hM : 0 ≤ M := ENNReal.toReal_nonneg.trans hX
  have hu := Regular.path (u := v) (v := w) g (by positivity : 0 ≤ M*(C/s)) r
    (fun _ hz d => slope hg hs hv hR hx hX hY (Critical.Cut.box_subset hr hz) d)
    (mem_box_norm.mpr he.le)
  have hv' : g v = 0 := by simp [g,D]
  have hw' : g w = D ν (X * (leg ν s v k - leg ν s w k)) R := by
    unfold g D
    rw [← neg_sub (leg ν s v k) (leg ν s w k),mul_neg,map_neg,map_neg,norm_neg]
  rw [hv',sub_zero,hw'] at hu
  exact ((le_abs_self _).trans hu).trans_eq (by rw [he]; ring)

theorem product_fourth (hg : IsGibbsState β ν) (hs : 8 ≤ s) (hv : ‖v‖ = (s:ℝ))
    (hx : DependsOn X (box (s/8) : Set Site))
    (hX : moment ν 8 (predict β (box (s/4-1)) X) ≤ M)
    (hY : moment ν 8 (predict β (move v (box (s/4-1))) (leg ν s v k)) ≤ C) :
    moment ν 4 (predict β (Bond.ball (3*s)) (X * leg ν s v k)) ≤ M*C := by
  obtain ⟨ha,hb⟩ := inside_quarter hs hv le_rfl
  have hy : v ∈ move v (box (s/4-1)) :=
    Finset.mem_map.mpr ⟨0,mem_box_norm.mpr (by simp),add_zero v⟩
  have h := product_moment hg (by norm_num : (1:ℝ≥0∞) ≤ 4) ha hb
    (disjoint_quarter hs hv) (support_quarter hs hx) (leg_depends ν s k hy)
  rw [show (2:ℝ≥0∞)*4 = 8 by norm_num] at h
  exact h.trans (mul_le_mul hX hY ENNReal.toReal_nonneg (ENNReal.toReal_nonneg.trans hX))

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Transfer
