module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Arm.Table

/-! Compact convergence for the actual tube cost at a moving
radius. Both physical length and radius can move, and the shift of
the limiting magnetic law is specified by that radius. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Table

open Filter MeasureTheory Set Real
open scoped Topology
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep
open Window.Pulse

open Critical NonGaussian

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
    {F : Finset Sweep.Site → ℝ} {b : ℝ} {t : ℕ → ℝ}
    {P : FieldLaw 2} {f : ℝ → FieldLaw 2 → ℝ}

theorem uniform (hf : Table ν S p F f) (hs : StripEntropy F b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Tendsto t atTop atTop) (hy : Tendsto (probe ν S p ∘ t) atTop (𝓝 P))
    {A : Type*} [TopologicalSpace A] [FirstCountableTopology A]
    {s : A → ℝ} {v : A → Spacing} (ha : Continuous s) (hv : Continuous v)
    {I : Set A} (hi : IsCompact I) :
    TendstoUniformlyOn (fun j x => Tube.arm F (v x).val (t j + s x))
      (fun x => f (v x).val (Orbit.timeAct p (s x) P)) atTop I := by
  have hk : P ∈ clusterLaws ν S p :=
    ⟨Selection.Speed.spacing ∘ t,tendsto_exp_neg_atTop_nhds_zero.comp ht,hy⟩
  have hc : Continuous (fun x => f (v x).val (Orbit.timeAct p (s x) P)) :=
    (hf.continuous hs hν hS hp).comp_continuous
      (hv.prodMk ((Orbit.continuous_timeAct hν hS hp hk).comp ha))
      (fun _ => ⟨mem_univ _,Orbit.timeAct_mem hν hS hp hk _⟩)
  apply (tendstoLocallyUniformlyOn_iff_tendstoUniformlyOn_of_compact hi).mp
  refine tendstoLocallyUniformlyOn_iff_forall_tendsto.mpr fun x _ => ?_
  apply tendsto_of_seq_tendsto
  intro z hz
  have hu := hz.snd.mono_right nhdsWithin_le_nhds
  have hshift := (ha.tendsto x).comp hu
  have htime : Tendsto (fun j => t (z j).1 + s (z j).2) atTop atTop := by
    refine tendsto_atTop_mono' _ ?_
      (tendsto_atTop_add_const_right atTop (s x - 1) (ht.comp hz.fst))
    filter_upwards [hshift.eventually_const_le (sub_one_lt _)] with j hj
    exact add_le_add_right hj _
  have hm := Orbit.tendsto_timeAct hν hS hp (ht.comp hz.fst) (hy.comp hz.fst) hshift
  have hlim := hf.moving hs htime hm
    (tendsto_subtype_rng.mp ((hv.tendsto x).comp hu)) (v x).property
  exact (((hc.tendsto x).comp hu).prodMk_nhds hlim).mono_right (nhds_le_uniformity _)

theorem physical (hf : Table ν S p F f) (hs : StripEntropy F b)
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (ht : Tendsto t atTop atTop) (hy : Tendsto (probe ν S p ∘ t) atTop (𝓝 P))
    {I : Set (Spacing × Spacing)} (hi : IsCompact I) :
    TendstoUniformlyOn (fun j x => excess F (exp (t j) * x.1.val) (exp (t j) * x.2.val))
      (fun x => f (x.2.val / x.1.val) (Orbit.timeAct p (log x.1.val) P)) atTop I := by
  let v : Spacing × Spacing → Spacing :=
    fun x => ⟨x.2.val / x.1.val,div_pos x.2.property x.1.property⟩
  have hv : Continuous v := ((continuous_subtypeVal.comp continuous_snd).div
    (continuous_subtypeVal.comp continuous_fst) (fun x => x.1.property.ne')).subtype_mk _
  have ha : Continuous (fun x : Spacing × Spacing => log x.1.val) :=
    (continuous_subtypeVal.comp continuous_fst).log (fun x => x.1.property.ne')
  have hlim := hf.uniform hs hν hS hp ht hy ha hv hi
  simpa only [v,Tube.arm,exp_add,exp_log (Subtype.property _),mul_assoc,
    mul_div_cancel₀ _ (ne_of_gt (Subtype.property _))] using hlim

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Arm.Table
end
