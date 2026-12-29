module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Free
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Block.Union.Complete
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Density
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Convergence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Coupling.Chain
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Extension.Contraction

/-! The given field coupling sees every fixed bounded continuous
reading in mean square. Approximation by a compact cylinder takes
place in the limiting field law. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch

open Filter MeasureTheory Critical Uniqueness
open NonGaussian (betaChi)
open scoped Topology Classical BoundedContinuousFunction
open QFTInfra.Foundation Recovery
open Recovery.Strong Recovery.Block

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily} {p : RealTest}
  {u : ℕ → ℕ} {Q : FieldLaw 2} {ι : Type*} {l : Filter ι} {j : ι → ℕ}
  {h : Realizes ν S p u Q} {V : Set (Point 2)}
  {Ξ : Type*} [MeasurableSpace Ξ] {ρ : Measure Ξ} [IsProbabilityMeasure ρ]
  {π : ℕ → Ξ → Spin} {G : Ξ → Field 2} {F : Field 2 →ᵇ ℝ}

theorem full_info {f : Field 2 → ℝ} (hf : Measurable f) :
    Measurable[Magnetic.info Set.univ] f := by
  obtain ⟨I,hI,hi⟩ := Union.probes_full
  obtain ⟨q,hq,rfl⟩ := Union.observe hI hi hf
  let _ : MeasurableSpace (Field 2) := Magnetic.info Set.univ
  exact hq.comp (Measurable.of_eval fun i => Magnetic.evaluate i.val.property.1 i.val.property.2)

theorem coupled_score (h : Realizes ν S p u Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : ∀ n, Measurable (π n)) (hl : ∀ n, ρ.map (π n) = ν.toMeasure)
    (hG : Measurable G) (hg : ρ.map G = Q.toMeasure)
    (ht : ∀ f : SpinTest 2, TendstoInMeasure ρ
      (fun n ξ => Window.normalized h n (π n ξ) f) atTop (fun ξ => G ξ f))
    (F : Field 2 →ᵇ ℝ) :
    Tendsto (fun n => ∫ ξ, (F (Window.normalized h n (π n ξ)) - F (G ξ))^2 ∂ρ)
      atTop (𝓝 0) := by
  let L (n : ℕ) := Window.normalized h n ∘ π n
  have hm (n) : Measurable (L n) :=
    ((lattice_scaled hS (probeUnit ν S p)) _).1.comp (hp n)
  have hv (μ : Measure (Field 2)) [IsProbabilityMeasure μ] : MemLp F 2 μ :=
    .of_bound F.continuous.measurable.aestronglyMeasurable ‖F‖
      (.of_forall fun ω => F.norm_coe_le_norm _)
  have hk : MeasurePreserving G ρ Q.toMeasure := ⟨hG,hg⟩
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  have hd : 0 < ε/10 := by positivity
  obtain ⟨Y,hy,he⟩ := Strong.Exterior.dense Q (full_info F.continuous.measurable) (hv _) hd
  obtain ⟨C,_,hc⟩ := hy.bounded
  let W := BoundedContinuousFunction.ofNormedAddCommGroup Y hy.continuous C hc
  have hlw := field_limit h hν hS (j := id) (l := atTop) tendsto_id ((F-W)^2)
  change Tendsto (fun n => ∫ σ, (F (Window.normalized h n σ) -
    Y (Window.normalized h n σ))^2 ∂vacuum) atTop
      (𝓝 (∫ ω, (F ω - Y ω)^2 ∂Q.toMeasure)) at hlw
  have htw := hy.converges hm hG ht
  filter_upwards [hlw.eventually_lt_const he,htw.eventually_lt_const hd] with n hn ht'
  have hu : MeasurePreserving (L n) ρ (ρ.map (L n)) := ⟨hm _,rfl⟩
  have : IsProbabilityMeasure (ρ.map (L n)) :=
    (Measure.isProbabilityMeasure_map_iff (hm n).aemeasurable).mpr inferInstance
  have hz := Strong.Coupling.chain ((hv _).comp_measurePreserving hu)
    ((hy.memLp _).comp_measurePreserving hu) ((hy.memLp _).comp_measurePreserving hk)
    ((hv _).comp_measurePreserving hk)
  simp only [Function.comp_apply] at hz
  rw [Strong.Extension.transport hu (hv _) (hy.memLp _),
    Strong.Extension.transport hk (hy.memLp _) (hv _)] at hz
  have hs : Measurable (Window.normalized h n) := ((lattice_scaled hS (probeUnit ν S p)) _).1
  have hρ : ρ.map (L n) = vacuum.map (Window.normalized h n) := by
    unfold L
    rw [← Measure.map_map hs (hp n),hl,
      show ν.toMeasure = vacuum from congrArg ProbabilityMeasure.toMeasure
        (StatisticalMechanics.free_unique hν NonGaussian.Threshold.free_at_chi)]
  have hm' : Measurable (fun ω => (F ω - Y ω)^2) :=
    (F.continuous.measurable.sub hy.continuous.measurable).pow_const _
  rw [hρ,integral_map hs.aemeasurable hm'.aestronglyMeasurable] at hz
  have he' : (∫ ω, (Y ω - F ω)^2 ∂Q.toMeasure) < ε/10 := by
    simp_rw [sub_sq_comm (Y _) (F _)]
    exact he
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  exact hz.trans_lt ((mul_lt_mul_of_pos_left (add_lt_add (add_lt_add hn ht') he')
    (show (0:ℝ) < 3 by norm_num)).trans (by linarith only [hε]))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Wall.Separation.Patch
