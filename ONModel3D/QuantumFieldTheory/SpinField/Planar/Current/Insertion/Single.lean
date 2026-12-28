module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Flow
public import Mathlib.Analysis.Calculus.ContDiff.Convolution

/-! The single current on overlapping magnetic tests. For each position the
kernel is locally integrable in all magnetic variables. Translation moves the
position into the tests, and all position derivatives act on them. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ENNReal ContDiff

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B : ℝ} {G : Mixed}
  {v : Point 2} {n : ℕ} {f : Fin n → SpinTest 2}

/-- The product of all magnetic tests in one assignment of components. -/
def tests (f : Fin n → SpinTest 2) (l : Fin n → Fin 2) (x : Config 2 n) : ℝ :=
  ∏ k, f k (x k) (l k)

/-- Integrate the current kernel against all magnetic tests at one position. -/
def single (G : Mixed) : Current.Insertion := fun n i f p =>
  ∫ x : Config 2 n, ∑ l : Fin n → Fin 2, flow G (axis i) l p x * tests f l x

theorem tests_smooth (f : Fin n → SpinTest 2) (l : Fin n → Fin 2) :
    ContDiff ℝ ∞ (tests f l) := by
  refine contDiff_prod fun k _ => ?_
  exact (EuclideanSpace.proj (𝕜 := ℝ) (l k)).contDiff.comp
    (((f k).smooth ⊤).comp (contDiff_apply ℝ (fun _ : Fin n => Point 2) k))

theorem tests_compact (hf : ∀ k, HasCompactSupport ⇑(f k)) (l : Fin n → Fin 2) :
    HasCompactSupport (tests f l) := by
  refine HasCompactSupport.of_support_subset_isCompact
    (isCompact_univ_pi fun k => hf k) fun x hx k _ => ?_
  by_contra h
  refine hx (Finset.prod_eq_zero (Finset.mem_univ k) ?_)
  rw [image_eq_zero_of_notMem_tsupport h]
  rfl

theorem axis_radius (i : Fin 3) : radius (axis (d := 2) i) = 1 := by
  simp [axis, radius, Pi.single_apply]

/-- The current is locally integrable in the magnetic positions, uniformly
including positions inside the magnetic windows. -/
theorem flow_local (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hv : radius v = 1) (l : Fin n → Fin 2) (p : Point 2) :
    LocallyIntegrable (flow G v l p) := by
  apply locallyIntegrable_iff.mpr
  intro A hA
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
  let L := Metric.closedBall (0 : Point 2) R
  obtain ⟨C, hC, hc⟩ := flow_norm (q := 1) hν hS h hs hv le_rfl
    (by linarith [h.upper]) (L := L) measure_closedBall_lt_top.ne n
  have hb := hc p l
  simp only [ENNReal.rpow_one] at hb
  have hi : IntegrableOn (flow G v l p) (Set.univ.pi fun _ : Fin n => L) :=
    ⟨(flow_slice_measurable hg v l p).restrict, hb.trans_lt hC.lt_top⟩
  refine hi.mono_set fun x hx k _ => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (norm_le_pi_norm x k).trans (hR x hx)

theorem flow_test_integrable (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hv : radius v = 1) (hf : ∀ k, HasCompactSupport ⇑(f k)) (l : Fin n → Fin 2)
    (p : Point 2) : Integrable fun x => flow G v l p x * tests f l x :=
  (flow_local hν hS h hs hg hv l p).integrable_smul_right_of_hasCompactSupport
    (tests_smooth f l).continuous (tests_compact hf l)

/-- The insertion is represented by the current kernel at every position. -/
theorem single_represents (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x}) :
    RepresentsCurrent G (single G) := by
  intro n i f p hf
  refine ⟨?_, rfl⟩
  exact integrable_finsetSum _ fun l _ =>
    flow_test_integrable hν hS h hs hg (axis_radius i) hf l p

/-- Common translations act only on the positions. -/
theorem flow_translate (hc : G.IsConformal fun _ => Δ) (v : Point 2) (l : Fin n → Fin 2)
    (p : Point 2) {y : Config 2 n} (hy : Function.Injective (Fin.cons 0 y : Config 2 (n + 1))) :
    flow G v l p (fun k => y k + p) = flow G v l 0 y := by
  have h := hc.correlations.primary.similarity (n + 1)
    (Fin.cons (.inr ((), v)) (Current.spin ∘ l)) _ hy 1 p 1 (by simp) one_pos
  rw [Real.one_rpow, one_mul] at h
  refine Eq.trans ?_ h
  unfold flow
  congr 1
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i
    · simp [ScalarCurrentKernel.transform]
    · rfl
  · funext i
    refine Fin.cases ?_ (fun k => ?_) i <;> simp

/-- All derivatives in the current position fall on the compact magnetic tests. -/
theorem single_smooth (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hc : G.IsConformal fun _ => Δ) (i : Fin 3) (hf : ∀ k, HasCompactSupport ⇑(f k)) :
    ContDiff ℝ ∞ (single G n i f) := by
  let : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
    Measure.pi.isAddHaarMeasure (fun _ : Fin n => (volume : Measure (Point 2)))
  have hg := hc.correlations.smooth
  let D : Point 2 → Config 2 n := fun p _ => -p
  have hD : ContDiff ℝ ∞ D := contDiff_pi.mpr fun _ => contDiff_neg
  have hterm (l : Fin n → Fin 2) :
      ContDiff ℝ ∞ fun p => ∫ x, flow G (axis i) l p x * tests f l x := by
    have hn : HasCompactSupport fun x => tests f l (-x) :=
      (tests_compact hf l).comp_homeomorph (Homeomorph.neg (Config 2 n))
    have hu := hn.contDiff_convolution_right (ContinuousLinearMap.mul ℝ ℝ) (μ := volume)
      (flow_local hν hS h hs hg (axis_radius i) l 0) ((tests_smooth f l).comp contDiff_neg)
    refine Eq.subst (motive := ContDiff ℝ ∞) (funext fun p => Eq.symm ?_) (hu.comp hD)
    rw [← integral_add_right_eq_self _ (fun _ : Fin n => p)]
    refine integral_congr_ae ?_
    filter_upwards [ae_injective_center 0 n] with y hy
    change flow G (axis i) l p (fun k => y k + p) * tests f l (fun k => y k + p) =
      flow G (axis i) l 0 y * tests f l (-(D p - y))
    rw [flow_translate hc _ l p hy]
    congr 2
    funext k
    simp [D]
  have he : single G n i f = fun p => ∑ l, ∫ x, flow G (axis i) l p x * tests f l x := by
    funext p
    exact integral_finsetSum _ fun l _ =>
      flow_test_integrable hν hS h hs hg (axis_radius i) hf l p
  rw [he]
  exact ContDiff.sum fun l _ => hterm l

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
