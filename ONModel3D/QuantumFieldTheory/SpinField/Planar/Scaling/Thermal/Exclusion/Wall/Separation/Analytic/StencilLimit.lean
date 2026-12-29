module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.Stencil
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Analytic.PhysicalFlux
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Parts

/-! For a fixed smooth translation cutoff the original lattice
shell tends to the ordinary integral with that same scalar cutoff.
All sites in the sum move relative to the actual integer centre. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment

open Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open scoped Topology ContDiff
open Stress.Fixed.Gap.Report renaming Test → TestBound
open Stress.Fixed.Construction.Response (integrable_weight)

variable {ι : Type*} {U : Ultrafilter ι} {Z : Experiment ι} {s : Marks}
    {p d : ℕ} {t R A B C : ℝ} {f : Point 2 → ℝ}

structure Window (R : ℝ) (f : Point 2 → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ f
  inside : f =ᶠ[𝓝 0] fun _ => 1
  support : ∀ y ∈ tsupport f, ‖y‖ ≤ R

theorem Window.compact (h : Window R f) : HasCompactSupport f :=
  (isCompact_closedBall (0 : Point 2) R).of_isClosed_subset (isClosed_tsupport _)
    (fun y hy => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact h.support _ hy))

theorem Window.continuous (h : Window R f) (j : Fin 3) : Continuous (coeff f j) :=
  (h.smooth.continuous_fderiv (by simp)).clm_apply continuous_const

theorem Window.bounded (h : Window R f) (j : Fin 3) : HasCompactSupport (coeff f j) :=
  h.compact.fderiv_apply ℝ (axis j)

theorem Window.radius (h : Window R f) (j : Fin 3) {y : Point 2}
    (hy : y ∈ tsupport (coeff f j)) : ‖y‖ ≤ R :=
  h.support _ (tsupport_fderiv_apply_subset ℝ (axis j) hy)

def actuate (f : Point 2 → ℝ) (v : Point 2) (a : ℝ) (x : Point 2) := a * f (x-v)

theorem work_actuate (h : Window R f) (v : Point 2) (a : ℝ) (G : Fin 3 → Point 2 → ℝ) :
    work G (actuate f v a) = a * ∫ y, ∑ j, coeff f j y * G j (v+y) := by
  rw [work,← integral_add_left_eq_self _ v,← integral_const_mul]
  refine integral_congr_ae (.of_forall fun y => ?_)
  have he := ((h.smooth.differentiable (by simp)
    ((v+y)-v)).hasFDerivAt.comp (v+y)
      ((hasFDerivAt_id (𝕜 := ℝ) (v+y)).sub_const v)).const_mul a
  have hd := he.fderiv
  rw [add_sub_cancel_left] at hd
  dsimp only
  rw [reaction,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hi : fderiv ℝ (actuate f v a) (v+y) (axis j) = a * coeff f j y :=
    DFunLike.congr_fun hd _
  rw [hi,mul_assoc]

def active (Z : Experiment ι) (s : Marks) (t : ℝ) (k : Fin (s.length+2)) (f : Point 2 → ℝ) :=
  ∀ j, ∀ y ∈ tsupport (coeff f j), Z.site s t k + y ∈ Z.free s t

theorem Fits.stencil_limit (h : Z.Fits (U : Filter ι) p d A B C)
    (hb : Current.BoundedTwist) (hw : ∀ i, TestBound (Z.W i) 1)
    (hA : 0 < A) (hB : 0 < B) (hC : 0 < C)
    (hd : Distinct s) (hi : Within shell s) (ht : Z.RegularTime t)
    (k : Fin (s.length+2)) (hf : Window R f) (hg : Z.active s t k f) :
    Tendsto (fun i => value (Z.W i) (Z.centers s t i)
      (Function.update (Z.letters s i) k (Z.stencil (fun a => Z.letters s a k) R f i)))
      (U : Filter ι)
      (𝓝 (∫ y, ∑ j, coeff f j y * Z.traction U s t j (Z.site s t k+y))) := by
  let v := Z.site s t k
  let G := fun j y => Z.traction U s t j (v+y)
  have hc (j) (y) (hy : y ∈ tsupport (coeff f j)) : ContinuousAt (G j) y :=
    continuousAt_const.mul (((h.field_continuous hb hw hA hB hC hd hi ht j).continuousAt
      ((Z.open_free s t).mem_nhds (hg j _ hy))).comp (continuousAt_const.add continuousAt_id))
  have hm (j) : Integrable (fun y => coeff f j y * G j y) := by
    simpa only [mul_comm] using integrable_weight (hf.continuous j) (hf.bounded j) (hc j)
  let K := Z.unit⁻¹^3
  have hu := h.positive
  have hK : 0 < K := by unfold K; positivity
  let T := fun j i b => K * Z.gridField s t j i (Z.centers s t i k + b)
  have hlim (j) : Tendsto (fun i => Cubature.weighted R (Z.N i) (coeff f j) (T j i))
      (U : Filter ι) (𝓝 (∫ y, coeff f j y * G j y)) := by
    refine Cubature.weighted_limit h.grows (hf.continuous j) (hf.bounded j)
      (fun _ hy => hf.radius j hy) (hc j) ?_
    intro δ hδ
    filter_upwards [h.uniform_field hb hw hA hB hC hd hi ht j k (hf.bounded j).isCompact
      (hg j) (div_pos hδ hK)] with i hj b hh
    dsimp only [T,G,traction,v,K]
    rw [← mul_sub,abs_mul,abs_of_pos hK]
    exact (lt_div_iff₀' hK).mp (hj _ hh)
  change Tendsto _ _ (𝓝 (∫ y, ∑ j, coeff f j y * G j y))
  rw [integral_finsetSum _ (fun j _ => hm j)]
  refine (tendsto_finsetSum Finset.univ (fun j _ => hlim j)).congr' ?_
  obtain ⟨_,_,hcost⟩ := Walk.costs (h.priced hA hB hC s) one_pos le_rfl
  filter_upwards [hcost,eventually_all.mpr fun j => h.stress j 1 one_pos le_rfl]
    with i hx hx'
  exact (stencil_value (Z := Z) ⟨(hw i).1,1,(hw i).2⟩ (fun j => (hx j).1)
    (fun j => (hx' j).1) k t R f).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch.Analytic.Parallel.Experiment
end
