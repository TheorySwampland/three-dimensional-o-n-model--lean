module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Variable

/-! A moving local source with unit exterior prediction is visible to
a bounded magnetic test beyond radius 3/16. The strict gap to radius
1/4 allows a single fixed exterior comparison, including along a
subsequence whose limiting law is not dilation invariant. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact

open Filter QuantumFieldTheory.SpinField
open Critical Planar.Scaling Thermal
open NonGaussian (betaChi)
open Bond (State Observable Test width Magnetic probe)
open Bond.Single (vector predicted Outside Tested)
open Bond.Single.Barrier.Compact (Approximation vector_unit Weak weak upper)
open Bond.Single.Barrier.Compact.Variable (stage stage_source stage_approximation Active)
open scoped InnerProductSpace Topology

variable {ν : State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
    {u r : ℕ → ℕ} {p : Ultrafilter ℕ} {X : ℕ → Observable} {ρ K M : ℝ}

/-- Truncation of the inner reading also supplies an absolute norm bound. -/
theorem bounded (ha : Approximation ν u p X) :
    ∃ L > (0 : ℝ), ∀ᶠ i in p, ‖vector ν (X i)‖ ≤ L := by
  obtain ⟨c,hc,G,hg⟩ := ha _ zero_lt_one
  refine ⟨1+c,by positivity,?_⟩
  filter_upwards [hg] with i hi
  refine (norm_le_norm_sub_add _ (c • vector ν (G i))).trans (add_le_add hi.2.2 ?_)
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  exact mul_le_of_le_one_right hc.le (vector_unit hi.1)

theorem detect (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (ha : Approximation ν u p X)
    (hn : ∀ᶠ i in p, ‖predicted ν (width 1 (u i)) (X i)‖ = 1) :
    (∃ L > (0 : ℝ), ∀ᶠ i in p, ‖vector ν (X i)‖ ≤ L) ∧
    ∃ w : Magnetic Q, Weak hS f h.pos p (fun i => vector ν (X i)) w ∧
      ∃ Y : Test, Outside (3/16) Y ∧ 0 < ⟪w,probe Q Y⟫_ℝ := by
  obtain ⟨L,hL,hb⟩ := bounded ha
  obtain ⟨w,_,hw⟩ := weak hS h.limit.1 hk hL.le hb
  refine ⟨⟨L,hL,hb⟩,w,hw,?_⟩
  by_contra! hz
  have ht : Tested w (3/16) 0 := fun Y hY => by simpa only [zero_mul] using hz Y hY
  have hc := upper hν hS hf h.strict.tendsto_atTop h.limit.1 hk ha hw
    (by norm_num : (1 : ℝ)/8 < 3/16) (by norm_num) le_rfl ht
    (by norm_num : (0 : ℝ) < 1/2)
  obtain ⟨i,hi,hj⟩ := (hn.and hc).exists
  rw [hi] at hj
  norm_num at hj

/-- For bounded local cosines the original power record already supplies
the approximating inner reading. The support radius may grow arbitrarily
slowly in comparison with the recording radius. -/
theorem detect_stage (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hρ : 0 < ρ) (hr : ρ < 3) (hK : 0 < K) (hM : 0 < M)
    (ht : Tendsto r (p : Filter ℕ) atTop)
    (hm : ∀ L : ℕ, ∀ᶠ i in p, L*r i ≤ u i)
    (ha : ∀ᶠ i in p, Active ν ρ K M (r i) (u i) (X i)) :
    (∃ L > (0 : ℝ), ∀ᶠ i in p, ‖vector ν (stage ν (u i) (X i))‖ ≤ L) ∧
    ∃ w : Magnetic Q, Weak hS f h.pos p (fun i => vector ν (stage ν (u i) (X i))) w ∧
      ∃ Y : Test, Outside (3/16) Y ∧ 0 < ⟪w,probe Q Y⟫_ℝ := by
  refine detect hν hS hf h hk (stage_approximation hν hρ hr hK hM ht hm ha) ?_
  filter_upwards [ht.eventually_gt_atTop 0,ha] with i hi hi'
  rw [stage_source]
  exact hi'.source_norm hK hM hi

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Threshold.Compact
end
