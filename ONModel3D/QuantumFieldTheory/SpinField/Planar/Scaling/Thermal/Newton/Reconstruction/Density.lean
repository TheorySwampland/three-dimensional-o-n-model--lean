module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Newton.Reconstruction.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.JointDensity

/-! A Radon measure for each labelled word and an off-diagonal density.
The cell bound uses only the source estimate on the current row. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction

open Critical MeasureTheory Filter QFTInfra.Foundation
open Set
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (RepresentsJointMeasure IsMesh summable_norm_joint_latticePoint tendsto_joint_latticeRiemannSum
    separatedConfigRegion isOpen_separatedConfigRegion separatedJointDensity
    measurable_separatedJointDensity separatedJointDensity_nonneg
    ae_separatedJointDensity_le_of_restrict_le integral_separatedJointDensity
    absolutelyContinuous_injective_of_separated_le)
open scoped ENNReal NNReal Topology

variable {N : ℕ+} {ν : ℕ → ProbabilityMeasure (SpinConfiguration N)}
  {a : ℕ → Spacing} {M : MomentFamily N} {n : ℕ}

variable {ρ : Measure (Config 2 n)}

namespace Joint

theorem re_nonneg (h : Joint ν a M)
    (l : Fin n → Fin N) (f : Test 2 n) (hf : ∀ x, 0 ≤ (f x).re) : 0 ≤ (M n l f).re := by
  apply ge_of_tendsto' ((Complex.continuous_re.tendsto _).comp (h.tendsto n l f))
  intro p
  simp only [Function.comp_apply,jointSum_apply,Complex.re_sum,Complex.re_ofReal_mul]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg ((h.rows p.1).positive.jointWeight_nonneg _ _ _) (hf _)

theorem im_eq_zero_of_real (h : Joint ν a M)
    (l : Fin n → Fin N) (f : Test 2 n) (hf : ∀ x, (f x).im = 0) : (M n l f).im = 0 := by
  refine tendsto_nhds_unique ((Complex.continuous_im.tendsto _).comp (h.tendsto n l f))
    (tendsto_const_nhds.congr fun p => ?_)
  simp only [Function.comp_apply,jointSum_apply,Complex.im_sum,Complex.im_ofReal_mul,hf,
    mul_zero,Finset.sum_const_zero]

theorem exists_wordMeasure (h : Joint ν a M)
    (n : ℕ) (l : Fin n → Fin N) :
    ∃ ρ : Measure (Config 2 n), ρ.Regular ∧ ∀ f : Test 2 n, HasCompactSupport ⇑f →
      Integrable ⇑f ρ ∧ M n l f = ∫ x, f x ∂ρ := by
  let embed : SchwartzMap (Config 2 n) ℝ →L[ℝ] Test 2 n :=
    SchwartzMap.postcompCLM Complex.ofRealCLM
  let A := Complex.reCLM.comp (((M n l).restrictScalars ℝ).comp embed)
  have hA (f : SchwartzMap (Config 2 n) ℝ) (hf : ∀ x, 0 ≤ f x) : 0 ≤ A f :=
    h.re_nonneg l (embed f) hf
  obtain ⟨ρ,hρ,hr⟩ := NonzeroQFT.exists_regularMeasure_of_nonneg_schwartz A.toLinearMap hA
  let : ρ.Regular := hρ
  have he (f : SchwartzMap (Config 2 n) ℝ) (hf : HasCompactSupport ⇑f) :
      M n l (embed f) = (∫ x, f x ∂ρ : ℝ) := by
    exact Complex.ext (hr f hf).2 (h.im_eq_zero_of_real l (embed f) (fun _ => rfl))
  refine ⟨ρ,hρ,fun F hF => ?_⟩
  have hi := F.continuous.integrable_of_hasCompactSupport hF (μ := ρ)
  let u := F.postcompCLM Complex.reCLM
  let v := F.postcompCLM Complex.imCLM
  have huv : F = embed u + Complex.I • embed v := by
    ext x
    exact (Complex.re_add_im (F x)).symm.trans (by simp [embed,u,v,mul_comm])
  refine ⟨hi,?_⟩
  calc
    M n l F = M n l (embed u) + Complex.I * M n l (embed v) := by
      conv_lhs => rw [huv,map_add,map_smul]
      rfl
    _ = (∫ x, (F x).re ∂ρ : ℝ) + Complex.I * (∫ x, (F x).im ∂ρ : ℝ) := by
      rw [he u (hF.comp_left (g := Complex.re) rfl),he v (hF.comp_left (g := Complex.im) rfl)]
      rfl
    _ = _ := by rw [mul_comm Complex.I]; exact integral_re_add_im hi

/-- The measure of one labelled word does not depend on which labels
are chosen at any other arity. -/
theorem exists_jointMeasure (h : Joint ν a M) :
    ∃ ρ : ∀ n, (Fin n → Fin N) → Measure (Config 2 n),
      ∀ l : ∀ n, Fin n → Fin N, ∀ n,
        RepresentsJointMeasure (fun m => M m (l m)) n (ρ n (l n)) := by
  choose ρ hρ using h.exists_wordMeasure
  exact ⟨ρ,fun l n => hρ n (l n)⟩

end Joint

theorem Joint.restrict_of_cellBound (h : Joint ν a M)
    (l : ∀ n, Fin n → Fin N)
    (hρ : RepresentsJointMeasure (fun m => M m (l m)) n ρ)
    {U : Set (Config 2 n)} (hu : IsOpen U) (C : ℝ≥0)
    (hc : ∀ᶠ j in atTop, ∀ z : Fin n → Site, jointPoint (a j) z ∈ U →
      |jointWeight (ν j) (a j) (l n) z| ≤ (C:ℝ) * (a j).val^(3*n)) :
    ρ.restrict U ≤ (C:ℝ≥0∞) • volume.restrict U := by
  let : ρ.Regular := hρ.1
  apply NonzeroQFT.measure_restrict_le_smul_of_integral_contDiff_le ρ volume hu C
  intro f hf hs ht hp
  let F := (hs.toSchwartzMap hf).postcompCLM Complex.ofRealCLM
  have he (x) : F x = (f x:ℂ) := rfl
  have hF : HasCompactSupport ⇑F := hs.comp_left (g := Complex.ofReal) rfl
  have heq : (M n (l n) F).re = ∫ x, f x ∂ρ := by
    rw [(hρ.2 F hF).2]
    simp only [he,integral_complex_ofReal,Complex.ofReal_re]
  rw [← heq]
  have hmesh : IsMesh (fun j => (a j).val) := ⟨fun j => (a j).property,h.vanishing⟩
  have hfst := jointFilter_fst
  have hleft := (Complex.continuous_re.tendsto _).comp (h.tsum (l n) F)
  have hright := ((tendsto_joint_latticeRiemannSum hmesh hf.continuous hs).const_mul (C:ℝ)).comp hfst
  refine le_of_tendsto_of_tendsto hleft hright ?_
  filter_upwards [hfst.eventually hc] with p hj
  let b := a p.1
  have hsum : Summable (fun z : Fin n → Site => f (jointPoint b z)) := by
    have hm := summable_norm_joint_latticePoint b.property n F
    simp only [he,Complex.norm_real,Real.norm_of_nonneg (hp _)] at hm
    exact hm
  have hl := (summable_jointTerm (ν p.1) b (l n) F).hasSum.mapL Complex.reCLM
  have hr := (hsum.mul_left (b.val^(3*n))).hasSum.mul_left (C:ℝ)
  refine le_of_tendsto_of_tendsto' hl hr fun Z => Finset.sum_le_sum fun z _ => ?_
  change ((jointWeight (ν p.1) b (l n) z : ℂ) * F (jointPoint b z)).re ≤
    (C:ℝ) * (b.val^(3*n) * f (jointPoint b z))
  rw [he,← Complex.ofReal_mul,Complex.ofReal_re,← mul_assoc]
  by_cases hz : jointPoint b z ∈ U
  · exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans (hj z hz)) (hp _)
  · have hz' : f (jointPoint b z) = 0 :=
      Function.notMem_support.mp (fun h' => hz (ht (subset_tsupport _ h')))
    rw [hz',mul_zero,mul_zero]

theorem Joint.measure_le_separated (h : Joint ν a M)
    (l : ∀ n, Fin n → Fin N) (hρ : RepresentsJointMeasure (fun m => M m (l m)) n ρ)
    (R : ℕ) (r : ℝ) (hr' : 0 < r) :
    ∃ C : ℝ≥0, ρ.restrict (separatedConfigRegion n R r) ≤
      (C:ℝ≥0∞) • (volume : Measure (Config 2 n)).restrict (separatedConfigRegion n R r) := by
  refine ⟨⟨cellConstant n r,(cellConstant_pos n r).le⟩,
    h.restrict_of_cellBound l hρ (isOpen_separatedConfigRegion ..) _ ?_⟩
  refine Eventually.of_forall fun j z hz => ?_
  have hi := h.rows j
  obtain ⟨i, he⟩ := hi.source
  exact he.cell_bound hi.reflected hi.symmetric hi.positive.twoPoint_nonneg (a j) (l n) z hr' (fun u v huv => (hz.2 u v huv).le)

theorem Joint.separatedDensity (h : Joint ν a M)
    {ρ : ∀ n, (Fin n → Fin N) → Measure (Config 2 n)}
    (hρ : ∀ l : Rotation.LabelChoice N, ∀ n,
      RepresentsJointMeasure (fun m => M m (l m)) n (ρ n (l n))) :
    Rotation.Represents M (fun n l => separatedJointDensity (ρ n l)) := by
  intro l n
  let : (ρ n (l n)).Regular := (hρ l n).1
  have hdom := h.measure_le_separated l (hρ l n)
  refine ⟨measurable_separatedJointDensity _,separatedJointDensity_nonneg _,?_,?_⟩
  · intro R r hr'
    obtain ⟨C,hC⟩ := hdom R r hr'
    exact ⟨C,ae_separatedJointDensity_le_of_restrict_le
      (isOpen_separatedConfigRegion ..).measurableSet C hC⟩
  · intro f hf hdis
    obtain ⟨hi,hm⟩ := (hρ l n).2 f hf
    obtain ⟨hg,hg'⟩ := integral_separatedJointDensity
      (absolutelyContinuous_injective_of_separated_le _ hdom) f hi hdis
    exact ⟨hg,hm.trans hg'⟩

theorem Joint.exists_separatedDensity (h : Joint ν a M) :
    ∃ K : Rotation.Kernel N, Rotation.Represents M K := by
  obtain ⟨ρ,hρ⟩ := h.exists_jointMeasure
  exact ⟨_,h.separatedDensity hρ⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Newton.Reconstruction
