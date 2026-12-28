module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk.Outside

/-! On every physical or trial vector an exterior multiplier
acts only on the base of the magnetic disintegration. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk

open Filter MeasureTheory StatisticalMechanics PhaseDiagram Function
open scoped Classical InnerProductSpace Topology
open Wall (Observable vacuum)
open Transfer (plane)
open Rank (Patch element coord bottom)
open FixedCenter.Large.Projection (lift inner_lift)

variable {h : ℕ}

namespace Gibbs

open Split (Mask Core Base rim trial readings)
open Cross.Plane (State value agrees)

theorem outside_rim (U : Exterior h) (S : Mask h) (hh : 1 ≤ h) (x : State) :
    ∀ᵐ p ∂Split.law S, rim S hh (outside U x) p = U.val p.1 • rim S hh x p := by
  let R := rim S hh
  let H : C(Base S,ℝ) := ⟨fun p => U.val p.1,U.val.continuous.comp continuous_fst⟩
  have hm : MemLp (⇑H • ⇑(R x)) 2 (Split.law S) :=
    (H.continuous.memLp_top_of_hasCompactSupport (.of_compactSpace _) (Split.law S)).smul
      (Lp.memLp _)
  let w := hm.toLp _
  have hw : ⇑w =ᵐ[Split.law S] ⇑H • ⇑(R x) := hm.coeFn_toLp
  have ht (G : readings) :
      dist w (R (trial h (U.val * G.val))) ≤ ‖U.val‖ * dist x (trial h G.val) := by
    rw [← R.dist_map x (trial h G.val),dist_eq_norm,dist_eq_norm]
    refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
    filter_upwards [Lp.coeFn_sub w (R (trial h (U.val * G.val))),
      Lp.coeFn_sub (R x) (R (trial h G.val)),hw,outside_trials U S hh G] with p h₁ h₂ h₃ h₄
    rw [h₁,h₂,Pi.sub_apply,Pi.sub_apply,h₃]
    change ‖U.val p.1 • R x p - rim S hh (trial h (U.val * G.val)) p‖ ≤ _
    rw [h₄,← smul_sub,norm_smul]
    exact mul_le_mul_of_nonneg_right (U.val.norm_coe_le_norm _) (norm_nonneg _)
  have hd : dist (R (outside U x)) w ≤ 2 * (‖U.val‖ * dist x x) := by
    refine (Split.dense_trials h).induction_on
      (p := fun y => dist (R (outside U x)) w ≤ 2 * (‖U.val‖ * dist x y)) x
      (isClosed_le continuous_const (by fun_prop)) fun G => ?_
    let z := trial h (U.val * G.val)
    refine (dist_triangle _ (R z) _).trans ?_
    rw [R.dist_map,← Cross.Plane.embed.dist_map,dist_comm _ w,two_mul]
    exact add_le_add (Split.compare_trial (outside_depends U) G.val (outside_ae U x)) (ht G)
  rw [dist_self,mul_zero,mul_zero] at hd
  have he := dist_eq_zero.mp (le_antisymm hd dist_nonneg)
  change ∀ᵐ p ∂Split.law S, R (outside U x) p = _
  rw [he]
  exact hw

end Gibbs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Positive.Disk
end
