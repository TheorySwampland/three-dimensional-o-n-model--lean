module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Exterior.Observation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Continuity
import Mathlib.MeasureTheory.Function.ConditionalExpectation.AEMeasurable

/-! A bounded continuous observation of the magnetic exterior can
be paired against the true unprojected lattice heat bond. The same
reading is obtained at every smaller prediction radius. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond

open Critical Critical.Interaction Filter MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {hS : IsRawField S}
    {Q : FieldLaw 2} {r s : Spacing} {F : Test} {n : ℕ}

theorem Outside.fill (hF : Outside r F) (ν : State) (hS : IsRawField S) (f : RealTest)
    (hn : 0 < n) (σ : SpinConfiguration 2) (η : Pattern 2 (ball (r.val * n))) :
    sample ν hS f (reciprocal n hn) F (fillRegion (ball (r.val * n)) σ η) =
      sample ν hS f (reciprocal n hn) F σ := by
  apply hF
  intro g
  have hs := ((lattice_scaled hS (probeUnit ν S f)) (reciprocal n hn)).2
  refine ((hs (fillRegion _ σ η) g.val).congr_fun ?_).unique (hs σ g.val)
  intro x
  by_cases hx : x ∈ ball (r.val * n)
  · have he := g.property (fun i => (reciprocal n hn).val * (x i : ℝ)) (by
      rw [radius_sample hn,div_lt_iff₀ (Nat.cast_pos.mpr hn)]
      exact mem_ball.mp hx)
    rw [he,inner_zero_left,inner_zero_left]
  simp only [fillRegion,dite_eq_right hx]

theorem Outside.bond (hF : Outside r F) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (f : RealTest) (hn : 0 < n) :
    ⟪(Unit.p ν n)⁻¹ • P ν (r.val*n) 0,read ν hS f (reciprocal n hn) F⟫_ℝ =
      (∫ σ, Unit.U ν 0 σ * sample ν hS f (reciprocal n hn) F σ ∂ν.toMeasure) / Unit.p ν n := by
  rw [real_inner_smul_left,real_inner_comm,P,read,ContinuousMap.inner_toLp,
    exterior_pair hν _ _ _ (hF.fill ν hS f hn),inv_mul_eq_div]
  simp only [starRingEnd_apply,star_trivial,wall_origin]

variable (h : AnnularSource ν hS f) (hν : IsFreeBoundaryState betaChi ν) (hf : f ≠ 0)
include h hν hf

theorem AnnularSource.exterior_limit {u : ℕ → ℕ} {hup : ∀ i, 0 < u i}
    (hu : Tendsto u atTop atTop) (hc : HasFieldLimit atTop
      (fun i => law ν S (probeUnit ν S f) (reciprocal (u i) (hup i))) Q)
    (hF : Outside r F) :
    Tendsto (fun i => (∫ σ, Unit.U ν 0 σ * sample ν hS f (reciprocal (u i) (hup i)) F σ
      ∂ν.toMeasure) / Unit.p ν (u i)) atTop (𝓝 ⟪insertionAt ν hS f r Q,probe Q F⟫_ℝ) := by
  have hv : Tendsto (fun i => r.val * (u i : ℝ) / u i) atTop (𝓝 r.val) :=
    tendsto_const_nhds.congr fun i => (mul_div_cancel_right₀ _ (Nat.cast_pos.mpr (hup i)).ne').symm
  exact ((h.wall hν hf hu hc hv).inner hc.1 (strong_read hS f hup ν Q F)).congr
    fun i => hF.bond hν hS f (hup i)

theorem AnnularSource.exterior_pair (hQ : Q ∈ clusterLaws ν S f)
    (hrs : r ≤ s) (hF : Outside s F) :
    ⟪insertionAt ν hS f r Q,probe Q F⟫_ℝ = ⟪insertionAt ν hS f s Q,probe Q F⟫_ℝ := by
  obtain ⟨a,ha,hl⟩ := hQ
  have hu := meshRadius_tendsto ha
  have hc := rounded_limit hν hS hf ha hl
  exact tendsto_nhds_unique (h.exterior_limit hν hf hu hc (hF.mono hrs))
    (h.exterior_limit hν hf hu hc hF)

theorem AnnularSource.exterior_measurable (hQ : Q ∈ clusterLaws ν S f) (r : Spacing) :
    AEStronglyMeasurable[exteriorSigma r] (insertionAt ν hS f r Q) Q.toMeasure := by
  obtain ⟨A,J,_,_,_,hs,_⟩ := h Q hQ
  obtain ⟨a,ha,hl⟩ := hQ
  have hu := meshRadius_tendsto ha
  have hc := rounded_limit hν hS hf ha hl
  obtain ⟨ht,_⟩ := hs.directed hν hu hc
  have hi : Intrinsic ν hS f (hs.profile.line ht) := by
    intro u hup hu hc
    obtain ⟨_,hd⟩ := hs.directed hν hu hc
    exact hd
  rw [hi.insertionAt_eq hu hc]
  have hr : 0 < 4 * r.val := mul_pos (by norm_num) r.property
  let M := lpMeas ℝ ℝ (exteriorSigma r) 2 Q.toMeasure
  have hm : A.sphere Q (4*r.val) ∈ M := by
    refine (isClosed_aestronglyMeasurable (F := ℝ) (p := 2) (μ := Q.toMeasure)
      (exteriorSigma_le r)).mem_of_tendsto (ht hr) ?_
    filter_upwards [A.support _ hr 1 zero_lt_one] with m hm
    exact (hm.1.outside.measurable.stronglyMeasurable.aestronglyMeasurable).congr
      (BoundedContinuousFunction.coeFn_toLp 2 Q.toMeasure ℝ _).symm
  exact mem_lpMeas_iff_aestronglyMeasurable.mp (M.smul_mem _ hm)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond
