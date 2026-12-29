module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.Slab
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin.SlabField
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Plane.Complex

/-! An L² limit that is eventually local to every time strip belongs to the time-zero record. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin

open Filter MeasureTheory Critical
open Critical.Rotation (Plane)
open Recovery.Strong.Magnetic (info info_le info_mono)
open Selection.Letter.Packet.Field.Plane (zeroRecord normal thickness)
open Selection.Letter.Packet.Field.Plane.Projection (strip upper lower)
open UniqueCFT.Entropy.Kosaki (lpMeas_iInf complexVector complexVector_parts complexVector_mem
  realPart imagPart realPart_mem imagPart_mem)
open scoped ContDiff Topology

variable {μ : FieldLaw 2} {M : MomentFamily 2}

private theorem strip_info_antitone :
    Antitone (fun j : ℕ => info (strip normal 0 (thickness j))) := by
  intro i j hij
  have ht : thickness j ≤ thickness i := by
    unfold thickness
    exact one_div_le_one_div_of_le (by positivity) (add_le_add_left (Nat.cast_le.mpr hij) 1)
  apply info_mono
  intro x hx
  simp only [strip, upper, lower, normal, Set.mem_inter_iff, Set.mem_ofPred_eq,
    zero_sub, zero_add] at hx ⊢
  exact ⟨(neg_le_neg ht).trans_lt hx.1, hx.2.trans_le ht⟩

theorem mem_planeSpace_of_strips {Y : Lp ℂ 2 μ.toMeasure}
    (hY : ∀ j : ℕ, Y ∈ lpMeas ℂ ℂ (info (strip normal 0 (thickness j))) 2 μ.toMeasure) :
    Y ∈ Recovery.Plane.planeSpace μ := by
  have he : lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure =
      ⨅ j : ℕ, lpMeas ℝ ℝ (info (strip normal 0 (thickness j))) 2 μ.toMeasure :=
    lpMeas_iInf μ.toMeasure (fun _ => info_le _) strip_info_antitone
  have hr : realPart Y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure := by
    rw [he, Submodule.mem_iInf]
    exact fun j => realPart_mem (hY j)
  have hi : imagPart Y ∈ lpMeas ℝ ℝ zeroRecord 2 μ.toMeasure := by
    rw [he, Submodule.mem_iInf]
    exact fun j => imagPart_mem (hY j)
  rw [← complexVector_parts Y]
  exact Submodule.add_mem _ (complexVector_mem hr)
    (Submodule.smul_mem _ _ (complexVector_mem hi))

theorem mem_planeSpace_of_strip_limit {v : ℕ → Lp ℂ 2 μ.toMeasure} {Y : Lp ℂ 2 μ.toMeasure}
    (ht : Tendsto v atTop (𝓝 Y))
    (hv : ∀ j : ℕ, ∀ᶠ n in atTop,
      v n ∈ lpMeas ℂ ℂ (info (strip normal 0 (thickness j))) 2 μ.toMeasure) :
    Y ∈ Recovery.Plane.planeSpace μ := by
  apply mem_planeSpace_of_strips
  intro j
  have hc : IsClosed
      (lpMeas ℂ ℂ (info (strip normal 0 (thickness j))) 2 μ.toMeasure : Set (Lp ℂ 2 μ.toMeasure)) :=
    isClosed_aestronglyMeasurable (info_le _)
  exact hc.mem_of_tendsto ht (hv j)

theorem mem_planeSpace_of_slab_limit (hm : RepresentsMoments μ M) {ψ : Plane → ℝ}
    (hψ : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) {Y : Lp ℂ 2 μ.toMeasure}
    (ht : Tendsto (fun n => fieldLeg hm (slabTest n hψ hc)) atTop (𝓝 Y)) :
    Y ∈ Recovery.Plane.planeSpace μ := by
  apply mem_planeSpace_of_strip_limit ht
  intro j
  have hε : 0 < thickness j := by unfold thickness; positivity
  filter_upwards [slabTest_support hψ hc (thickness j) hε] with n hn
  apply fieldLeg_mem_lpMeas hm (slabTest_compact n hψ hc)
  intro x hx
  have htime : |x 0| < thickness j := by
    have hball : (Reading.event x).1 ∈ Metric.ball 0 (thickness j) := (hn hx).1
    simpa only [Reading.event_apply, Metric.mem_ball, Real.dist_eq, sub_zero] using hball
  simpa only [strip, upper, lower, normal, Set.mem_inter_iff, Set.mem_ofPred_eq,
    zero_sub, zero_add] using abs_lt.mp htime

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.Margin
