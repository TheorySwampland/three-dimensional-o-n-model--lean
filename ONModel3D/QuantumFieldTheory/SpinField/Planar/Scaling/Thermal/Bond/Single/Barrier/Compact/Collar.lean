module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Collar.Limit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Collar.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact.Upper

/-! The unit wall prediction of a uniformly approximable local signal is
measurable in the adjacent open shell. Truncations use one ultrafilter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact

open Critical Critical.Interaction Filter MeasureTheory
open NonGaussian (betaChi)
open Stress.Fixed
open scoped InnerProductSpace Topology BoundedContinuousFunction

variable {ν : Bond.State} {S : LatticeFamily} {f : RealTest} {Q : FieldLaw 2}
  {u : ℕ → ℕ} {hu : ∀ i, 0 < u i}
  {l : Filter ℕ} {X : ℕ → Bond.Observable} {w : Magnetic Q}

open StatisticalMechanics
variable {p : Ultrafilter ℕ} {Δ : ℝ}

theorem Adjacent.bounded (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hf : f ≠ 0) (h : Uniqueness.Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop)
    (hs : Scales Q Δ) (hX : ∀ᶠ i in p, Gap.Report.Test (X i) 1)
    (hi : ∀ᶠ i in p, DependsOn (X i) (inner (u i) : Set Site)) :
    ∃ v : Magnetic Q, Germ 1 v ∧
      StrongOn hS f h.pos p (fun i => predicted ν (width 1 (u i)) (X i)) v := by
  have ht := h.strict.tendsto_atTop
  have hl := h.limit.1
  have ha : Approximation ν u p X := by
    intro d hd
    refine ⟨1,one_pos,X,?_⟩
    filter_upwards [hX,hi] with i hx hy
    exact ⟨hx,hy,by simpa only [one_smul,sub_self,norm_zero] using hd.le⟩
  obtain ⟨w,_,hw⟩ := weak (x := fun i => vector ν (X i)) hS hl hk zero_le_one
    (hX.mono fun _ hx => vector_unit hx)
  have hv := prediction hν hS hf ht hl hk hs ha hw
  refine ⟨_,Adjacent.unit hs ?_,hv⟩
  intro r hr hr'
  refine le_of_forall_pos_le_add fun d hd => ?_
  refine le_of_tendsto ((hv.norm hl hk).pow 2) ?_
  filter_upwards [Adjacent.bound hν hS hf ht hl hk hX hw hi hr hr' hd] with i hii
  rw [← real_inner_self_eq_norm_sq,inner_predicted hν]
  exact hii

theorem StrongOn.scale {x : ℕ → Vector ν} {c : ℝ} {hS : IsRawField S}
    (hx : StrongOn hS f hu l x w) (hc : 0 < c) :
    StrongOn hS f hu l (fun i => c • x i) (c • w) := by
  intro ε he
  obtain ⟨F,hF,hF'⟩ := hx _ (div_pos he hc)
  refine ⟨c • F,?_,?_⟩
  · have heq : probe Q (c • F) = c • probe Q F :=
      map_smul (BoundedContinuousFunction.toLp 2 Q.toMeasure ℝ) c F
    rw [heq,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
    exact (lt_div_iff₀' hc).mp hF
  filter_upwards [hF'] with i hi
  let a := reciprocal (u i) (hu i)
  have heq : read ν hS f a (c • F) = c • read ν hS f a F :=
    map_smul (ContinuousMap.toLp 2 ν.toMeasure ℝ) c (sample ν hS f a F)
  rw [heq,← smul_sub,norm_smul,Real.norm_eq_abs,abs_of_pos hc]
  exact (lt_div_iff₀' hc).mp hi

theorem germ {v : Magnetic Q}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hf : f ≠ 0)
    (h : Uniqueness.Realizes ν S f u Q) (hk : (p : Filter ℕ) ≤ atTop) (hs : Scales Q Δ)
    (hX : Approximation ν u p X)
    (hv : StrongOn hS f h.pos p (fun i => predicted ν (width 1 (u i)) (X i)) v) :
    Germ 1 v := by
  apply Collar.mem.mp
  change v ∈ (Collar.subspace Q 1 : Set (Magnetic Q))
  rw [← (Collar.closed Q 1).closure_eq]
  refine Metric.mem_closure_iff.mpr fun ε hε => ?_
  obtain ⟨c,hc,G,hg⟩ := hX _ (half_pos hε)
  obtain ⟨w,hw,hw'⟩ := Adjacent.bounded (X := G) hν hS hf h hk hs
    (hg.mono fun _ hi => hi.1) (hg.mono fun _ hi => hi.2.1)
  refine ⟨c • w,(Collar.subspace Q 1).smul_mem c (Collar.mem.mpr hw),?_⟩
  rw [dist_eq_norm]
  refine lt_of_le_of_lt ?_ (half_lt_self hε)
  refine le_of_tendsto ((hv.sub (hw'.scale hc)).norm h.limit.1 hk) ?_
  filter_upwards [hg] with i hi
  rw [← predicted_smul]
  refine (predict_contraction hν _ _ _).trans ?_
  rw [vector_smul]
  exact hi.2.2

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Bond.Single.Barrier.Compact
end
