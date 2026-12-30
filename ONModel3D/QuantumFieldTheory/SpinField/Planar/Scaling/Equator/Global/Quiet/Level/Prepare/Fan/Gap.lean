module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Fan.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Hemisphere.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Prepare.Bound.Sector
import Mathlib.Tactic.Linarith

/-! For a masked density the earliest rays read zero. They give no
contribution to the sum even if rotated through the whole gap. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level

open Critical Filter MeasureTheory Set Real
open QFTInfra.Foundation (Point)
open Critical.Rotation (Plane)
open Recovery.Plane (future)
open Rigid.Special.Axis.Margin (slabTime slabTest)
open Rigid.Special.Axis.Reading (event)
open scoped Topology

variable {Q : FieldLaw 2} {M : MomentFamily 2} {hm : RepresentsMoments Q M}
    {c Δ A s : ℝ} {F : Point 2 → ℝ} {n N : ℕ}

theorem RayReading.zero (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    {ψ : Plane → ℝ} {Y : Lp ℝ 2 Q.toMeasure} (hY : RayReading hm c ψ Y) (hz : ∀ p, ψ p = 0) :
    Y = 0 := by
  obtain ⟨_,hX,_⟩ := id hY
  refine tendsto_nhds_unique (hY.limit hu hX.smooth hX.compact)
    (tendsto_const_nhds.congr fun m => ?_)
  have he : slabTest m hX.smooth hX.compact = 0 := by
    refine SchwartzMap.ext fun x => ?_
    change slabTime m (event x).1 * ψ (event x).2 = 0
    rw [hz,mul_zero]
  rw [he]
  exact (map_zero (Stack.readLinear hu)).symm

theorem Upper.masked_gap {d : ℝ} (h : Upper d A F) (s : ℝ) (n : ℕ) (x : Point 2)
    (hx : (h.masked s).cut n x ≠ 0) : 1 ≤ n*x 0 ∧ s*x 2 < 2*x 0 := by
  have hh := ((h.masked s).window n).gap x hx
  have hf : x ∈ future := pos_of_mul_pos_right (one_pos.trans_le hh) n.cast_nonneg
  refine ⟨hh,lt_of_not_ge fun he => hx ?_⟩
  rw [Upper.cut_apply,mask_zero hf he,mul_zero,zero_mul]

theorem Upper.zero_ray (hu : Stress.UnitCovariance (Q.map fun w => c • w) Δ)
    (h : Upper (3-Δ) A F) (hs : 0 < s) (hs' : s ≤ 1) {Y : ℝ → Lp ℝ 2 Q.toMeasure}
    (hY : ∀ θ, RayReading hm c (leaf n ((h.masked s).cut n) θ) (Y θ))
    (θ : ℝ) (hθ : θ ∈ Icc 0 π) (hle : θ ≤ s/4) : Y θ = 0 :=
  (hY θ).zero hu fun _ => Classical.byContradiction fun hp =>
    hle.not_gt (leaf_small (h.masked_gap s n) hs hs' hθ hp)

namespace Fan
open Stack

theorem quad_eq_total (ht : ∀ θ, MeasurePreserving (tiltField θ) Q.toMeasure Q.toMeasure)
    (hN : 0 < N) {Y : ℝ → Lp ℝ 2 Q.toMeasure} (hY : ∀ θ ∈ Icc 0 π, θ ≤ s/4 → Y θ = 0) :
    quad N (fun θ => Lp.compMeasurePreserving _ (ht θ) (Y θ)) =
    total (rotated ht s (fun i : Fin N => Y (node N i))) := by
  rw [quad,total,← Fin.sum_univ_eq_sum_range]
  refine congrArg ((π/N) • ·) (Finset.sum_congr rfl fun i _ => ?_)
  rcases le_total (s/4) (node N i) with he|he
  · exact congrArg (fun θ => Lp.compMeasurePreserving _ (ht θ) (Y (node N i)))
      (show node N i = angle s i from (max_eq_right he).symm)
  · have hz (θ : ℝ) : Lp.compMeasurePreserving _ (ht θ) (Y (node N i)) = 0 := by
      rw [hY _ (node_mem hN i.isLt.le) he]
      exact map_zero (Lp.compMeasurePreservingₗᵢ ℝ _ (ht θ))
    exact (hz _).trans (hz (angle s i)).symm

end Fan
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level
