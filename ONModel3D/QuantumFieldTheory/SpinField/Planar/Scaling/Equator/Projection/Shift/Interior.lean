module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift.Pair
import NonzeroQFT.RegularityPropagation
import Mathlib.Tactic.Ring

/-!
# Holomorphy after returning the transported window to fixed support
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift

open Critical QFTInfra.Foundation Inversion ConformalFieldTheory.Ward
open UniqueCFT.Diamond (minkowski time)
open scoped Real Topology


open MeasureTheory Complex UniqueCFT.Modular QFTInfra.WightmanAxiom Set Filter Metric
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {J : JointField 2 E (Fin 2)} {g f : RealTest} {Δ c : ℝ} {z : ℂ}

def fixed (Δ c : ℝ) (g f : RealTest) (z : ℂ) := pair g f (analytic Δ c z)

theorem fixed_continuous (Δ c : ℝ) (hg : Inside region g) (hf : Inside region f)
    (hz : z ∈ Borchers.interior) : Continuous (fixed Δ c g f z) := by
  refine pair_continuous hg hf (fun x hx y hy => ?_)
  exact (analytic_continuous Δ c hz hx hy).comp
    (f := fun p : Point 2 × Point 2 => (z,p)) (continuousAt_const.prodMk_nhds continuousAt_id)

theorem fixed_integrable (Δ c : ℝ) (hg : Inside region g) (hf : Inside region f)
    (hz : z ∈ Borchers.interior) : Integrable (fixed Δ c g f z) :=
  pair_integrable hg hf (fixed_continuous Δ c hg hf hz)

theorem matrix_formula (ht : TwoPoint J Δ c) (hg : Inside region g) (hf : Inside region f)
    (hz : z ∈ Borchers.interior) :
    matrix Δ c g hf z = ∫ p, fixed Δ c g f z p := by
  rw [matrix, sample, fixed, iterated (sample_integrable ht hg hf (Borchers.punctured_le (Borchers.interior_le hz))),
    iterated (fixed_integrable Δ c hg hf hz)]
  refine integral_congr_ae (Eventually.of_forall fun x => ?_)
  dsimp only
  apply congrArg ((g x : ℂ) * ·)
  have he := action_integral Δ hf z.re (vertical Δ c z.im x)
  simp only [real_smul, ofReal_mul] at he
  rw [he]
  refine integral_congr_ae (Eventually.of_forall fun y => ?_)
  by_cases hy : y ∈ tsupport ⇑f
  · dsimp only
    rw [← center_value Δ c x (hf.2 hy) hz.1.ne']
    ring
  · simp [image_eq_zero_of_notMem_tsupport hy]

theorem fixed_diff (Δ c : ℝ) (hg : Inside region g) (hf : Inside region f)
    (p : Point 2 × Point 2) :
    DifferentiableOn ℂ (fun z => fixed Δ c g f z p) Borchers.interior := by
  by_cases h : p ∈ box g f
  · exact (analytic_diff Δ c (hg.2 h.1) (hf.2 h.2)).const_mul (f p.2 : ℂ)
      |>.const_mul (g p.1 : ℂ)
  · simp only [fixed, outside h]
    exact differentiableOn_const _

private theorem fixed_bound (Δ c : ℝ) (hg : Inside region g) (hf : Inside region f)
    {K : Set ℂ} (hk : IsCompact K) (hs : K ⊆ Borchers.interior) :
    ∃ B : ℝ, ∀ z ∈ K, ∀ p, ‖fixed Δ c g f z p‖ ≤ B := by
  have ha : ContinuousOn (fun p : ℂ × Point 2 × Point 2 => analytic Δ c p.1 p.2.1 p.2.2)
      (K ×ˢ box g f) := by
    rintro ⟨z, x, y⟩ h
    exact (analytic_continuous Δ c (hs h.1) (hg.2 h.2.1) (hf.2 h.2.2)).continuousWithinAt
  have hc : ContinuousOn (fun p : ℂ × Point 2 × Point 2 => fixed Δ c g f p.1 p.2)
      (K ×ˢ box g f) :=
    (continuous_ofReal.comp (g.continuous.comp (continuous_fst.comp continuous_snd))).continuousOn.mul
      ((continuous_ofReal.comp (f.continuous.comp (continuous_snd.comp continuous_snd))).continuousOn.mul ha)
  obtain ⟨B, hb⟩ := (hk.prod (box_compact hg hf)).exists_bound_of_continuousOn hc
  refine ⟨max B 0, fun z hz p => ?_⟩
  by_cases hp : p ∈ box g f
  · exact (hb (z,p) ⟨hz,hp⟩).trans (le_max_left _ _)
  · rw [fixed, outside hp, norm_zero]
    exact le_max_right _ _

theorem analytic_matrix (ht : TwoPoint J Δ c) (hg : Inside region g) (hf : Inside region f) :
    DifferentiableOn ℂ (matrix Δ c g hf) Borchers.interior := by
  let μ := (volume : Measure (Point 2 × Point 2)).restrict (box g f)
  have : IsFiniteMeasure μ := ⟨by
    unfold μ
    rw [Measure.restrict_apply_univ]
    exact (box_compact hg hf).measure_lt_top⟩
  let R := fun w => ∫ p, fixed Δ c g f w p ∂μ
  have he : EqOn (matrix Δ c g hf) R Borchers.interior := by
    intro w hw
    exact (matrix_formula ht hg hf hw).trans
      (setIntegral_eq_integral_of_forall_compl_eq_zero (fun _ hp => outside hp _)).symm
  refine DifferentiableOn.congr ?_ he
  intro z hz
  obtain ⟨r, hr, hd⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (Borchers.interior_open.mem_nhds hz)
  obtain ⟨B, hb⟩ := fixed_bound Δ c hg hf (isCompact_closedBall z r) hd
  have hs := ball_subset_closedBall.trans hd
  have hR : DifferentiableOn ℂ R (ball z r) :=
    differentiableOn_integral_of_bounded_holomorphic (μ := μ) (H := fixed Δ c g f) (B := B)
      isOpen_ball (fun p => (fixed_diff Δ c hg hf p).mono hs)
      (fun w hw => (fixed_continuous Δ c hg hf (hs hw)).aestronglyMeasurable)
      (fun w hw => hb w (ball_subset_closedBall hw))
  exact (hR.differentiableAt (ball_mem_nhds _ hr)).differentiableWithinAt

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Projection.Shift
end
