module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Cutoff
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Standard

/-! The same four-arm constant and the same first doubling work on all
heated limits with a positive axial reading. The original lattice rows
and their two punctured graphs are retained through both limits. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open scoped Topology

/-- The threshold for each mesh may depend on the limiting experiment.
The fourth-power constant is chosen before that experiment. -/
theorem uniform (ht : Current.BoundedTwist) :
    ∃ K ≥ (1:ℝ), ∀ {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
      {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2} {G : ℝ → ℝ}
      (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P),
      Tendsto T atTop atTop → 0 ≤ q →
      Tendsto (fun i => Thermal.rate betaChi T m (u i) q) atTop (𝓝 0) →
      Reheat.AxisLimit ν S p T q u h.pos G → (∃ r > (0:ℝ), 0 < G r) →
      Magnify.Cutoff (h.lattice hS) P G K 17 := by
  obtain ⟨η,hη,c,hc,C,hC,hg⟩ := Length.Remote.growth ht
  obtain ⟨M,hM,d,ha⟩ := axial_bound ht hg hη hc
  refine ⟨max 1 (M * (2048:ℝ)^3),le_max_left ..,?_⟩
  intro ν S p T q u Q P G hS h hT hq hz hl hpos
  obtain ⟨r,hr,hr'⟩ := hpos
  have han : Reheat.Anchor ν S p T q u h.pos :=
    ⟨r,hr,G r / 2,half_pos hr',(hl r hr).eventually_const_le (half_lt_self hr')⟩
  have hstrict := hl.strict han hT hq h.strict.tendsto_atTop hz hg hη hc hC
  have ho := Reheat.orbit_of_limit hS h hT hq hz hl hstrict hg hc
  intro Y hY Δ hΔ s hs hy
  have hd := (ho.cluster_strict hY).2.dimension (ho.power hY hΔ)
  obtain ⟨good,he,hr⟩ := readings hS h hT hq hz hl ho hg hc hs hy.1 hΔ
  exact ⟨good,he,fun v hv _ => (hr v hv).rate hs hd.2 ha hM (le_max_right ..)⟩

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q η : ℝ} {u : ℕ → ℕ} {Q P : FieldLaw 2}

theorem cutoff (ht : Current.BoundedTwist) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => Thermal.rate betaChi T m (u i) q) atTop (𝓝 0))
    (ho : Reheat.Orbit P (Reheat.profile P) η) :
    ∃ K ≥ (1:ℝ), Magnify.Cutoff (h.lattice hS) P (Reheat.profile P) K 17 := by
  obtain ⟨K,hK,hu⟩ := uniform ht
  exact ⟨K,hK,hu hS h hT hq hz (Reheat.axis_limit hν hS hp h hT hq)
    ⟨1,zero_lt_one,ho.strict.positive _ zero_lt_one⟩⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
