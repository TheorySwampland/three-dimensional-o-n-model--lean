module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm.Rate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Magnify.Tests
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Row

/-! Select the original heated meshes simultaneously for every fixed
separation. The constants do not depend on the cluster or the chosen
sequence of magnifications. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm

open Critical Filter MeasureTheory
open NonGaussian (betaChi)
open Critical.Interaction (Scales)
open scoped Topology

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {T : ℕ → ℝ} {q : ℝ} {u : ℕ → ℕ} {Q P Y : FieldLaw 2}
    {G : ℝ → ℝ} {η c C Δ : ℝ} {s : ℕ → ℝ}

theorem readings (hS : IsRawField S) (h : HeatedLimit ν S p T q u Q P)
    (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => Thermal.rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : Reheat.AxisLimit ν S p T q u h.pos G) (ho : Reheat.Orbit P G η)
    (hg : Reheat.Growth η c C) (hc : 0 < c)
    (hs : Tendsto s atTop atTop) (hy : Tendsto (zoom P G ∘ s) atTop (𝓝 Y))
    (hΔ : Scales Y Δ) :
    ∃ good : ℕ → ℕ → Prop, (∀ i, ∀ᶠ j in atTop, good i j) ∧
      ∀ v : ℕ → ℕ, (∀ i, good i (v i)) → Readings (h.lattice hS ∘ v) s Δ := by
  let a := fun i => max (s i) 1
  have ha (i) : 0 < a i := zero_lt_one.trans_le (le_max_right ..)
  have he : s =ᶠ[atTop] a := (hs.eventually_ge_atTop 1).mono fun _ hi =>
    (max_eq_left hi).symm
  have hu : Tendsto (zoom P G ∘ a) atTop (𝓝 Y) :=
    hy.congr' (he.fun_comp (zoom P G))
  obtain ⟨good,hg',hdiag⟩ := ho.common_rows hS h hT hq hz hl hg hc ha (hs.congr' he) hu
  refine ⟨good,hg',fun v hv => ?_⟩
  obtain ⟨hd,hpow⟩ := hdiag v hv
  refine ⟨hd.band,hd.mass.congr' ?_,fun t ht => (hpow Δ hΔ t ht).congr' ?_⟩
  · filter_upwards [he] with i hi
    rw [hi]
    rfl
  · filter_upwards [he] with i hi
    rw [hi, mul_comm (t*a i), mul_comm (a i)]
    rfl

theorem cutoff_of_axis (ht : Current.BoundedTwist) (hS : IsRawField S)
    (h : HeatedLimit ν S p T q u Q P) (hT : Tendsto T atTop atTop) (hq : 0 ≤ q)
    (hz : Tendsto (fun i => Thermal.rate betaChi T m (u i) q) atTop (𝓝 0))
    (hl : Reheat.AxisLimit ν S p T q u h.pos G) (ho : Reheat.Orbit P G η)
    (hg : Reheat.Growth η c C) (hc : 0 < c) :
    ∃ K ≥ (1:ℝ), Magnify.Cutoff (h.lattice hS) P G K 17 := by
  obtain ⟨M,hM,d,ha⟩ := axial_bound ht hg ho.strict.gap hc
  refine ⟨max 1 (M * (2048:ℝ)^3),le_max_left ..,fun Y hY Δ hΔ s hs hy => ?_⟩
  have hd := (ho.cluster_strict hY).2.dimension (ho.power hY hΔ)
  obtain ⟨good,he,hr⟩ := readings hS h hT hq hz hl ho hg hc hs hy.1 hΔ
  exact ⟨good,he,fun v hv _ => (hr v hv).rate hs hd.2 ha hM (le_max_right ..)⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Arm
end
