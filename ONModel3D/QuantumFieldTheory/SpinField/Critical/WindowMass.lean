module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Wave
import NonzeroQFT.Magnetization

/-! Fourier mass in a bounded frequency ball. Fatou's lemma suffices
both when removing the spatial cutoff and when sending the mesh to zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical

open MeasureTheory Filter QFTInfra.Foundation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint summable_norm_latticePoint)
open scoped Topology

def windowMass (R : ℝ) (G : Point 2 → ℂ) : ℝ :=
  ∫ ξ in Metric.closedBall (0 : Point 2) R, ‖G ξ‖^2

theorem windowMass_nonneg (R : ℝ) (G : Point 2 → ℂ) : 0 ≤ windowMass R G :=
  integral_nonneg fun _ => sq_nonneg _

/-- Every nonzero signed real test has positive Fourier mass in some
fixed finite ball. The ball may depend on the test. -/
theorem exists_windowMass_pos {f : RealTest} (hf : f ≠ 0) :
    ∃ R : ℝ, 0 < R ∧ 0 < windowMass R (windowTransform f) := by
  obtain ⟨ξ,hξ⟩ := exists_windowTransform_ne_zero hf
  let R := ‖ξ‖ + 1
  have hR : 0 < R := by unfold R; positivity
  let g (x : Point 2) := ‖windowTransform f x‖^2
  have hc : Continuous g := (continuous_windowTransform f).norm.pow 2
  have hi : IntegrableOn g (Metric.closedBall 0 R) :=
    hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)
  have hu : IsOpen (Function.support g ∩ Metric.ball 0 R) :=
    (isOpen_ne_fun hc continuous_const).inter Metric.isOpen_ball
  refine ⟨R,hR,(setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hi).mpr ?_⟩
  refine (hu.measure_pos volume ⟨ξ,?_,?_⟩).trans_le
    (measure_mono (Set.inter_subset_inter_right _ Metric.ball_subset_closedBall))
  · exact pow_ne_zero _ (norm_ne_zero_iff.mpr hξ)
  · rw [Metric.mem_ball,dist_zero_right]
    exact lt_add_one _

theorem windowMass_le_of_tendsto {R : ℝ} {G : Point 2 → ℂ}
    {u : ℕ → Point 2 → ℂ} {B : ℕ → ℝ} {b : ℝ}
    (hc : Continuous G) (hm : ∀ j, Continuous (u j))
    (ht : ∀ ξ, Tendsto (fun j => u j ξ) atTop (𝓝 (G ξ)))
    (hb : 0 ≤ b) (hB : Tendsto B atTop (𝓝 b))
    (hle : ∀ᶠ j in atTop, windowMass R (u j) ≤ B j) : windowMass R G ≤ b := by
  let ρ : Measure (Point 2) := volume.restrict (Metric.closedBall 0 R)
  let v (j : ℕ) (ξ : Point 2) := ENNReal.ofReal (‖u j ξ‖^2)
  have hv (ξ) : liminf (fun j => v j ξ) atTop = ENNReal.ofReal (‖G ξ‖^2) :=
    (ENNReal.tendsto_ofReal ((ht ξ).norm.pow 2)).liminf_eq
  have hmass (F : Point 2 → ℂ) (hF : Continuous F) :
      ENNReal.ofReal (windowMass R F) = ∫⁻ ξ, ENNReal.ofReal (‖F ξ‖^2) ∂ρ :=
    ofReal_integral_eq_lintegral_ofReal
      ((hF.norm.pow 2).continuousOn.integrableOn_compact (isCompact_closedBall _ _))
      (Eventually.of_forall fun _ => sq_nonneg _)
  have hmeas (j) : Measurable (v j) := ((hm j).norm.pow 2).measurable.ennreal_ofReal
  have h := lintegral_liminf_le (μ := ρ) (u := atTop) hmeas
  simp only [hv] at h
  rw [← ENNReal.ofReal_le_ofReal_iff hb, hmass G hc]
  refine h.trans ?_
  rw [← (ENNReal.tendsto_ofReal hB).liminf_eq]
  refine liminf_le_liminf ?_
  filter_upwards [hle] with j hj
  exact (hmass _ (hm j)).symm.trans_le (ENNReal.ofReal_le_ofReal hj)

def finiteTransform (b : Spacing) (f : RealTest) (S : Finset Site) (ξ : Point 2) : ℂ :=
  ∑ z ∈ S, b.val^3 • (planeWave ξ (latticePoint b.val z) * (f (latticePoint b.val z) : ℂ))

theorem continuous_finiteTransform (b : Spacing) (f : RealTest) (S : Finset Site) :
    Continuous (finiteTransform b f S) :=
  continuous_finsetSum _ fun z _ =>
    ((continuous_planeWave_left (latticePoint b.val z)).mul_const _).const_smul (b.val^3)

theorem norm_waveTerm (b : Spacing) (f : RealTest) (z : Site) (ξ : Point 2) :
    ‖b.val^3 • (planeWave ξ (latticePoint b.val z) * (f (latticePoint b.val z) : ℂ))‖ =
      b.val^3 * ‖f (latticePoint b.val z)‖ := by
  rw [norm_smul,Real.norm_of_nonneg (pow_nonneg b.property.le _),norm_mul,norm_planeWave,
    one_mul,Complex.norm_real]

theorem continuous_sampledTransform (b : Spacing) (f : RealTest) :
    Continuous (sampledTransform b f) := by
  apply continuous_tsum _
    ((summable_norm_latticePoint b.property f).mul_left (b.val^3))
  · exact fun z ξ => (norm_waveTerm b f z ξ).le
  · exact fun z =>
      ((continuous_planeWave_left (latticePoint b.val z)).mul_const _).const_smul (b.val^3)

theorem tendsto_finiteTransform (b : Spacing) (f : RealTest) (ξ : Point 2) :
    Tendsto (fun S : Finset Site => finiteTransform b f S ξ) atTop (𝓝 (sampledTransform b f ξ)) :=
  (Summable.of_norm_bounded ((summable_norm_latticePoint b.property f).mul_left (b.val^3))
    (fun z => (norm_waveTerm b f z ξ).le)).hasSum

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical
end
