module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Angle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion.Charge
import NonzeroQFT.AngularVolume

/-! The unit charge on arbitrary overlapping tests. At almost every magnetic
configuration the sphere identities give the divergence of the kernel. Joint
local integrability then permits integration against all compact tests. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion

open Critical QFTInfra.Foundation QFTInfra.CFT
open Critical.Interaction hiding radius
open Scaling NonGaussian QFTInfra.Field.CorrelationFunction
open Filter MeasureTheory
open scoped Topology ENNReal ContDiff
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
  {z : Spacing → Spacing} {μ : FieldLaw 2} {M : MomentFamily 2}
  {W : JointDistribution 2 (Fin 2)} {K : Kernel 2} {Δ B C : ℝ} {G : Mixed}
  {v : Point 2} {n : ℕ} {f : Fin n → SpinTest 2}

/-- The center and all spectators are integrated together, including all
coincidences. -/
theorem flow_joint (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hg : ∀ n l, ContDiffOn ℝ ∞ (G n l) {x | Function.Injective x})
    (hv : radius v = 1) (l : Fin n → Fin 2) :
    LocallyIntegrable fun w : Point 2 × Config 2 n => flow G v l w.1 w.2 := by
  apply locallyIntegrable_iff.mpr
  intro A hA
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
  let L := Metric.closedBall (0 : Point 2) R
  let Y : Set (Config 2 n) := Set.univ.pi fun _ => L
  obtain ⟨D, hD, hd⟩ := flow_norm (q := 1) hν hS h hs hv le_rfl
    (by linarith [h.upper]) (L := L) measure_closedBall_lt_top.ne n
  simp only [ENNReal.rpow_one] at hd
  have hm := flow_measurable hg v l
  have hi : IntegrableOn (fun w : Point 2 × Config 2 n => flow G v l w.1 w.2) (L ×ˢ Y) := by
    refine ⟨hm.restrict, ?_⟩
    have hr : (volume : Measure (Point 2 × Config 2 n)).restrict (L ×ˢ Y) =
        ((volume : Measure (Point 2)).restrict L).prod
          ((volume : Measure (Config 2 n)).restrict Y) := (Measure.prod_restrict L Y).symm
    have hm' := hm.restrict (s := L ×ˢ Y)
    rw [hr] at hm' ⊢
    rw [HasFiniteIntegral, lintegral_prod _ hm'.eNorm]
    refine (lintegral_mono fun p => hd p l).trans_lt ?_
    rw [lintegral_const, Measure.restrict_apply_univ]
    exact ENNReal.mul_lt_top hD.lt_top measure_closedBall_lt_top
  refine hi.mono_set fun w hw => ⟨?_, fun k _ => ?_⟩
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_fst_le w).trans (hR w hw)
  · rw [Metric.mem_closedBall, dist_zero_right]
    exact (norm_le_pi_norm w.2 k).trans ((norm_snd_le w).trans (hR w hw))

/-- Almost every spectator configuration gives a locally integrable current. -/
theorem flow_center {l : Fin n → Fin 2} (hf : LocallyIntegrable fun w : Point 2 × Config 2 n =>
    flow G v l w.1 w.2) : ∀ᵐ y : Config 2 n, LocallyIntegrable fun p => flow G v l p y := by
  have ht (m : ℕ) : ∀ᵐ y : Config 2 n, y ∈ Metric.closedBall 0 (m : ℝ) →
      IntegrableOn (fun p => flow G v l p y) (Metric.closedBall 0 (m : ℝ)) := by
    have hi := hf.integrableOn_isCompact
      ((isCompact_closedBall 0 (m : ℝ)).prod (isCompact_closedBall 0 (m : ℝ)))
    rw [IntegrableOn, Measure.volume_eq_prod, ← Measure.prod_restrict] at hi
    exact (ae_restrict_iff' Metric.isClosed_closedBall.measurableSet).mp hi.prod_left_ae
  filter_upwards [ae_all_iff.mpr ht] with y hy
  apply locallyIntegrable_iff.mpr
  intro A hA
  obtain ⟨R, hR⟩ := hA.exists_bound_of_continuousOn continuous_id.continuousOn
  obtain ⟨m, hm⟩ := exists_nat_ge (max ‖y‖ R)
  refine (hy m (by simpa using (le_max_left _ _).trans hm)).mono_set fun p hp => ?_
  rw [Metric.mem_closedBall, dist_zero_right]
  exact (hR p hp).trans ((le_max_right _ _).trans hm)

/-- The charge identity supplies all sphere fluxes at a separated word. -/
theorem flow_flux (hk : IsCurrentKernel K Δ C G) (l : Fin n → Fin 2) {y : Config 2 n}
    (hy : Function.Injective y)
    (hi : ∀ i, LocallyIntegrable fun p => flow G (axis i) l p y) :
    HasSphereFlux (fun i p => flow G (axis i) l p y) y (fun k =>
      G n (Function.update (Current.spin ∘ l) k (vary ((Current.spin ∘ l) k))) y) := by
  refine ⟨hi, fun c r hr hn => ?_⟩
  obtain ⟨h₁, h₂⟩ := hk.charge () n (Current.spin ∘ l) y hy c r hr hn
  refine ⟨h₁, ?_⟩
  rw [show (3 : ℝ) = ((2 : ℕ) : ℝ) + 1 by norm_num]
  exact h₂

/-- The divergence at almost every magnetic configuration, for all components
of the spectators together. -/
theorem flow_angle (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hk : IsCurrentKernel K Δ C G) {ξ : Point 2 → ℝ} (hξ : ContDiff ℝ 1 ξ)
    (hc : HasCompactSupport ξ) (n : ℕ) :
    ∀ᵐ x : Config 2 n, Function.Injective x ∧ ∀ l : Fin n → Fin 2,
      (∑ i, ∫ p, slope ξ i p * flow G (axis i) l p x) = ∑ k,
        G n (Function.update (Current.spin ∘ l) k (vary ((Current.spin ∘ l) k))) x *
          ξ (x k) := by
  have hi : ∀ᵐ x : Config 2 n, ∀ (l : Fin n → Fin 2) (i : Fin 3),
      LocallyIntegrable fun p => flow G (axis i) l p x := by
    refine ae_all_iff.mpr fun l => ae_all_iff.mpr fun i => ?_
    exact flow_center (v := axis i) (l := l)
      (flow_joint hν hS h hs hk.conformal.correlations.smooth (axis_radius i) l)
  filter_upwards [ae_injective_config n, hi] with x hx hl
  exact ⟨hx, fun l => angle_flux (flow_flux hk l hx (hl l)) hξ hc⟩

theorem single_ward (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (h : IsConformalScalingLimit ν S z μ M W K Δ) (hs : HasPairLimit K G Δ B)
    (hk : IsCurrentKernel K Δ C G) : UnitWard μ (single G) := by
  intro n f hf ξ hξ
  have hg := hk.conformal.correlations.smooth
  have hξ₁ : ContDiff ℝ 1 ξ := ξ.smooth 1
  have hj (i : Fin 3) (l : Fin n → Fin 2) := flow_joint hν hS h hs hg (axis_radius i) l
  let Φ (i : Fin 3) (l : Fin n → Fin 2) (w : Point 2 × Config 2 n) : ℝ :=
    slope ξ i w.1 * tests f l w.2 * flow G (axis i) l w.1 w.2
  have hΦ (i : Fin 3) (l : Fin n → Fin 2) : Integrable (Φ i l) (volume.prod volume) := by
    have hc : HasCompactSupport fun w : Point 2 × Config 2 n =>
        slope ξ i w.1 * tests f l w.2 := by
      refine HasCompactSupport.of_support_subset_isCompact
        (IsCompact.prod (slope_compact hξ i) (tests_compact hf l)) fun w hw => ?_
      have h := mul_ne_zero_iff.mp hw
      exact ⟨subset_tsupport _ h.1, subset_tsupport _ h.2⟩
    exact (hj i l).integrable_smul_left_of_hasCompactSupport
      (((slope_continuous hξ₁ i).comp continuous_fst).mul
        ((tests_smooth f l).continuous.comp continuous_snd)) hc
  have hleft (i : Fin 3) : (∫ p, fderiv ℝ ξ p (Pi.single i 1) * single G n i f p) =
      ∑ l : Fin n → Fin 2, ∫ x, ∫ p, Φ i l (p, x) := by
    have he (p : Point 2) : fderiv ℝ ξ p (Pi.single i 1) * single G n i f p =
        ∑ l : Fin n → Fin 2, ∫ x, Φ i l (p, x) := by
      rw [single, integral_finsetSum _ fun l _ =>
        flow_test_integrable hν hS h hs hg (axis_radius i) hf l p, Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (.of_forall fun x => ?_)
      simp only [Φ, slope]
      ring
    simp only [he]
    rw [integral_finsetSum _ fun l _ => (hΦ i l).integral_prod_left]
    exact Finset.sum_congr rfl fun l _ =>
      integral_integral_swap (f := fun p x => Φ i l (p, x)) (hΦ i l)
  have hm (k : Fin n) := moment_tests (f := Function.update f k (variation ξ (f k))) h
    fun j => by
      by_cases hj : j = k
      · subst hj
        rw [Function.update_self]
        exact Lattice.Contact.variation_compact (hf j) ξ
      · rw [Function.update_of_ne hj]
        exact hf j
  have hpoint : ∀ᵐ x : Config 2 n, (∑ i, ∑ l : Fin n → Fin 2, ∫ p, Φ i l (p, x)) =
      ∑ k, ∑ l : Fin n → Fin 2, K n l x *
        tests (Function.update f k (variation ξ (f k))) l x := by
    filter_upwards [flow_angle hν hS h hs hk hξ₁ hξ n] with x ⟨hx, hi⟩
    rw [← charge_tests hk ξ f x hx, Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← hi l, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← integral_mul_const]
    refine integral_congr_ae (.of_forall fun p => ?_)
    simp only [Φ]
    ring
  change (∑ i, ∫ p, fderiv ℝ ξ p (Pi.single i 1) * single G n i f p) = _
  simp only [hleft, (hm _).2]
  have h₁ (i : Fin 3) (l : Fin n → Fin 2) : Integrable fun x => ∫ p, Φ i l (p, x) :=
    (hΦ i l).integral_prod_right
  simp only [← integral_finsetSum _ fun l _ => h₁ _ l,
    ← integral_finsetSum _ fun l _ => (hm _).1 l]
  rw [← integral_finsetSum _ fun i _ => integrable_finsetSum _ fun l _ => h₁ i l,
    ← integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ => (hm k).1 l]
  exact integral_congr_ae hpoint

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Insertion
end
