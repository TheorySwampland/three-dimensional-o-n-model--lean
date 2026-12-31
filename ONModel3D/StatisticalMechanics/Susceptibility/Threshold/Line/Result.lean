module

public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Input
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line.Wall
public import ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Step.Drift

/-! A single free box for the normalized remote covariance and for
each first spatial difference. The constants can depend on the size
of the starting support. The moment order is always 128. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line

open Filter PhaseDiagram QuantumFieldTheory.SpinField Synchronous
open Critical Planar.Scaling
open NonGaussian (betaChi)
open Equator.Rigid.Special (primaryLaws)
open Direction (moment)

variable {ν : State} {S : LatticeFamily} {f : RealTest} {N J : ℕ → ℕ}
    {ρ c C d A : ℝ} {t j : ℕ} {F : ℕ → Determinant.Frame}

/-- The strict extra dyadic decay for a signed, centered scalar,
uniform over the free-box unit ball without any spatial regularity
of the initial reading. -/
theorem uniform (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop)
    (ha : Orbit.Approaches (Orbit.mesh_law ν S f N hN) J (primaryLaws ν S f))
    (hρ : 11/4 < ρ) (hr : ρ < 95/32)
    (href : Orbit.Reference (fun i => Orbit.profile ν hS f hN i t) J (t+1) ((2:ℝ)^ρ) c C)
    (ht : t+1 ≤ j) :
    ∃ q > (1:ℝ), ∃ K > (0:ℝ), ∀ᶠ i in atTop, ∀ V : Reading,
      Unit.Scalar V → E ν V = 0 → DependsOn V (box (2^j*N i) : Set Site) →
      moment (XY.freeLaw betaChi (box (4*(2^j*N i)))) (128:ℕ) V ≤ 1 →
      ∀ k, j ≤ k → k ≤ J i →
        let R := Projection.row ν (N i) (Orbit.reading ν hS f hN i t)
        let v := Projection.vec ν V
        |R.coeff v k| ≤ K ∧ q^k * R.error v k ≤ K ∧ ‖R.P k v‖ ≤ K * R.D k := by
  have hrow : Thermal.Detect.Row betaChi ν :=
    ⟨⟨half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩,
      free_unique hν NonGaussian.Threshold.free_at_chi⟩
  obtain ⟨n,A,hA,h⟩ := Moment.compare
  obtain ⟨s,hj,hM,hs⟩ := input hν hS hf hN hLate ha hρ hr href ht (mul_pos zero_lt_two hA)
  obtain ⟨q,hq,K,hK,hk⟩ := hs.uniform
  refine ⟨q,hq.1,K,hK,?_⟩
  subst j
  filter_upwards [hk,hLate.eventually_ge_atTop n] with i hi hn V hv he hx hm
  rw [← Moment.freeCube_eq] at hm
  exact hi _ (raw_test (N := N) (i := i) hν (h hrow) hM
    (hn.trans (Nat.le_mul_of_pos_left _ (by positivity))) hv he hx hm)

theorem drift (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (hN : ∀ i, 0 < N i) (hLate : Tendsto N atTop atTop) (hJ : Tendsto J atTop atTop)
    (ha : Orbit.Approaches (Orbit.mesh_law ν S f N hN) J (primaryLaws ν S f))
    (hρ : 11/4 < ρ) (hr : ρ < 95/32)
    (href : Orbit.Reference (fun i => Orbit.profile ν hS f hN i t) J (t+1) ((2:ℝ)^ρ) c C)
    (hd : Detector ν N J (fun i => Orbit.reading ν hS f hN i t) F d A) :
    Step.Drift betaChi F N := by
  have he := free_unique hν NonGaussian.Threshold.free_at_chi
  subst ν
  have hrow : Thermal.Detect.Row betaChi (XY.freeState betaChi) :=
    ⟨⟨half_le_self NonGaussian.Threshold.betaChi_pos.le,le_rfl⟩,rfl⟩
  have hpow := tendsto_pow_atTop_atTop_of_one_lt (by decide : (1:ℕ) < 2)
  constructor
  · intro B
    filter_upwards [hd.far,(hpow.comp hJ).eventually_ge_atTop B] with i hi hb
    exact hi.2.1.mono (Set.compl_subset_compl.mpr (Finset.coe_subset.mpr
      (Cut.box_subset (Nat.mul_le_mul_right _ (hb.trans (Nat.le_mul_of_pos_left _ (by decide)))))))
  obtain ⟨n,W,hW,h⟩ := Moment.compare
  refine .of_forall fun B => ?_
  obtain ⟨j,ht,hb⟩ := ((eventually_ge_atTop (t+1)).and (hpow.eventually_ge_atTop B)).exists
  obtain ⟨s,hj,hM,hs⟩ := input hν hS hf hN hLate ha hρ hr href ht (mul_pos zero_lt_two hW)
  obtain ⟨K,hK,hk⟩ := (action hN hLate hJ (h hrow) hM hd hs).bound
  obtain ⟨L,_,hl⟩ := action_difference hN hLate hJ (h hrow) hM hd hs
  refine ⟨128,max K L,by decide,hK.le.trans (le_max_left ..),?_⟩
  subst j
  filter_upwards [hk,hl] with i hi hi'
  have hsub := Cut.box_subset (Nat.mul_le_mul_right (N i) hb)
  refine ⟨box (4*(2^s.t*N i)),hsub.trans (Cut.box_subset (Nat.le_mul_of_pos_left _
    (by decide))),?_,?_⟩
  · intro V hv
    rw [← Moment.freeCube_eq]
    exact (hi V (hv.mono (Finset.coe_subset.mpr hsub))).trans
      (mul_le_mul_of_nonneg_right (le_max_left ..) ENNReal.toReal_nonneg)
  intro j V hv
  rw [← Moment.freeCube_eq]
  exact (hi' j V (hv.mono (Finset.coe_subset.mpr hsub))).trans
    (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (le_max_right ..) (Nat.cast_nonneg _))
      ENNReal.toReal_nonneg)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Line
