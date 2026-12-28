module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Grid.Third

/-! # Compact parameter estimate for two ordered motions and their spatial derivative -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation

open Critical Critical.Interaction NonGaussian MeasureTheory Filter
open StatisticalMechanics.PhaseDiagram
open QFTInfra.Lattice.MaximalCorrelation (signedPermutation)
open scoped Topology


open QFTInfra.Foundation


open Matrix
open scoped ContDiff

private abbrev Design :=
  (Point 2 →L[ℝ] Point 2) × Motion × Motion × Point 2

private def family (W : Grid.Window) (k : ℝ) (p : Design) (y : Point 2) : ℝ :=
  fderiv ℝ (fderiv ℝ W.value) (p.1 y)
    (p.1 (speed k 0 p.2.1 y)) (p.1 (speed k 0 p.2.2.1 y)) +
    fderiv ℝ W.value (p.1 y) (p.1 (-(speed k 0 p.2.1 y ⨯₃ p.2.2.1.2)))

private theorem cross_smooth {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F G : E → Point 2} (hF : ContDiff ℝ ∞ F) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun t => F t ⨯₃ G t) := by
  apply contDiff_pi.mpr
  intro i
  simp only [cross_apply]
  fin_cases i <;> dsimp <;> fun_prop

private theorem centered_speed_smooth (k : ℝ) {X : Design × Point 2 → Motion}
    (hX : ContDiff ℝ ∞ X) :
    ContDiff ℝ ∞ (fun p : Design × Point 2 => speed k 0 (X p) p.2) := by
  simp only [speed_eq, velocity, map_zero, LinearMap.zero_apply, add_zero]
  exact ((hX.fst.const_smul k).add (cross_smooth contDiff_snd hX.snd)).neg

private theorem smooth_family (W : Grid.Window) (k : ℝ) :
    ContDiff ℝ ∞ (family W k).uncurry := by
  have hA : ContDiff ℝ ∞ (fun p : Design × Point 2 => p.1.1) := contDiff_fst.fst
  have hY := centered_speed_smooth k contDiff_fst.snd.fst
  have hZ := centered_speed_smooth k contDiff_fst.snd.snd.fst
  have hc := (cross_smooth hY contDiff_fst.snd.snd.fst.snd).neg
  have h₁ := W.smooth.fderiv_right (m := ∞) (by simp)
  have h₂ := h₁.fderiv_right (m := ∞) (by simp)
  have hz := hA.clm_apply (contDiff_snd (𝕜 := ℝ) (n := ∞))
  exact (((h₂.comp hz).clm_apply (hA.clm_apply hY)).clm_apply (hA.clm_apply hZ)).add
    ((h₁.comp hz).clm_apply (hA.clm_apply hc))

theorem exists_local_bound (W : Grid.Window) (k : ℝ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : SpinGroup 3) (Y Z : Motion) (y : Point 2),
      ‖Y‖ ≤ 1 → ‖Z‖ ≤ 1 → ‖y‖ ≤ 1 →
      ‖fderiv ℝ (orderedProfile W k g 0 Y Z) y‖ ≤ C := by
  let f := fun p : Design => fderiv ℝ (family W k p) p.2.2.2
  have he : Continuous f := ((smooth_family W k).fderiv
    (show ContDiff ℝ ∞ (fun p : Design => p.2.2.2) from contDiff_snd.snd.snd) (by simp)).continuous
  obtain ⟨C, hC⟩ := (isCompact_closedBall (0 : Design) 2).exists_bound_of_continuousOn he.continuousOn
  refine ⟨1 + |C|, by positivity, fun g Y Z y hY hZ hy => ?_⟩
  have hg : ‖orient g⁻¹‖ ≤ 2 := (orient g⁻¹).opNorm_le_bound (by norm_num) (Grid.turn_le _)
  have hm : (orient g⁻¹, Y, Z, y) ∈ Metric.closedBall (0 : Design) 2 := by
    rw [Metric.mem_closedBall, dist_zero_right]
    have ht : (1 : ℝ) ≤ 2 := by norm_num
    exact max_le hg (max_le (hY.trans ht) (max_le (hZ.trans ht) (hy.trans ht)))
  exact (hC _ hm).trans (by linarith [le_abs_self C])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Chain.Variation
end
