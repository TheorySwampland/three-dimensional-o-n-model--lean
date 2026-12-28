module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Response.Reading

/-! A compactly supported solenoidal test that does not move either
magnetic probe. Its diagonal response is strictly positive and its full Ward
response is zero. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response

open Critical Filter MeasureTheory QFTInfra.Foundation QFTInfra.CFT
open OrderedPhase.Wick (axisDerivative)
open StatisticalMechanics.Stiffness.Joint (axisDerivative_comm compact_axisDerivative
  tsupport_axisDerivative_subset)
open scoped Topology ContDiff

variable {G : ScalarStressKernel 2 (Fin 2)} {T : Insertion} {μ : FieldLaw 2} {Δ B : ℝ}

/-- The chosen three centers can be thickened to three independent supports
on which the mixed derivative keeps its sign. -/
theorem exists_detection_radius (hg : G.IsConformal (fun _ => Δ))
    (h3 : HasStressThreePoint G Δ) (hΔ : 0 < Δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ p : Triple, dist p.1 (planar 3 4) < r →
      dist (p.2 0) 0 < r → dist (p.2 1) pole < r →
      Function.Injective (Fin.cons p.1 p.2) ∧ 0 < diagonalCurl G p := by
  let q := sectionPoint 3 4
  have hq : Function.Injective (Fin.cons q.1 q.2) := section_distinct (by norm_num)
  have hi : ∀ᶠ p : Triple in 𝓝 q, Function.Injective (Fin.cons p.1 p.2) :=
    contDiff_cons_triple.continuous.continuousAt
      ((isOpen_injective_config 3).mem_nhds hq)
  have hp : ∀ᶠ p : Triple in 𝓝 q, 0 < diagonalCurl G p :=
    (diagonalCurl_smooth hg hq).continuousAt.eventually_const_lt (diagonalCurl_pos hg h3 hΔ)
  obtain ⟨r, hr, h⟩ := Metric.mem_nhds_iff.mp (hi.and hp)
  refine ⟨r, hr, fun p hz hx hy => h ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
  refine ⟨hz, (dist_pi_lt_iff hr).mpr ?_⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy

/-- Realization of the first row of the two-by-two Ward system. -/
theorem curl_detector (hg : G.IsConformal (fun _ => Δ)) (h3 : HasStressThreePoint G Δ)
    (hΔ : 0 < Δ) (hi : IsStressInsertion G Δ B T) :
    ∃ u : Test, u.speed = 0 ∧ 0 < reading T u .diagonal := by
  obtain ⟨r, hr, hr'⟩ := exists_detection_radius hg h3 hΔ
  obtain ⟨ψ, hψ⟩ := exists_probe (planar 3 4) hr
  obtain ⟨f, hf⟩ := exists_probe 0 hr
  obtain ⟨g, hgf⟩ := exists_probe pole hr
  have hsep (z x y : Point 2) (hz : z ∈ tsupport ⇑ψ) (hx : x ∈ tsupport ⇑f)
      (hy : y ∈ tsupport ⇑g) :
      Function.Injective (Fin.cons z (![x,y] : Config 2 2)) :=
    (hr' (z, ![x,y]) (hψ.support _ hz) (hf.support _ hx) (hgf.support _ hy)).1
  have hs (p : Triple) (h : p ∈ tsupport (packet ψ f g)) :
      Function.Injective (Fin.cons p.1 p.2) ∧ 0 < diagonalCurl G p := by
    obtain ⟨hz, hx, hy⟩ := packet_support h
    exact hr' p (hψ.support _ hz) (hf.support _ hx) (hgf.support _ hy)
  have hf₀ := subset_tsupport _ hf.center
  have hg₀ := subset_tsupport _ hgf.center
  have hψ₀ := subset_tsupport _ hψ.center
  have hd : Disjoint (tsupport ⇑f) (tsupport ⇑g) := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    exact (hsep _ x x hψ₀ hx hy).ne (by decide : (1 : Fin 3) ≠ 2) rfl
  have hf' (x) (hx : x ∈ tsupport ⇑f) : x ∉ tsupport ⇑ψ :=
    fun hz => (hsep x x _ hz hx hg₀).ne (by decide : (0 : Fin 3) ≠ 1) rfl
  have hg' (y) (hy : y ∈ tsupport ⇑g) : y ∉ tsupport ⇑ψ :=
    fun hz => (hsep y _ y hz hf₀ hy).ne (by decide : (0 : Fin 3) ≠ 2) rfl
  let u : Test := ⟨f, g, ψ, 0, hf.compact, hgf.compact, hψ.compact, hd,
    fun x hx => by simpa only [Pi.single_zero, Pi.zero_apply] using velocity_off (hf' x hx),
    fun x hx => velocity_off (hg' x hx)⟩
  refine ⟨u, rfl, ?_⟩
  rw [reading_curl hg hi u (fun p h => (hs p h).1)]
  let : Measure.IsAddHaarMeasure (volume : Measure Triple) := Insertion.windowVolume 2
  exact weighted_integral_pos (packet_smooth ψ f g).continuous
    (packet_compact hψ.compact hf.compact hgf.compact)
    (fun p h => (diagonalCurl_smooth hg (hs p h).1).continuousAt)
    (fun p h => (hs p h).2) (packet_nonneg hψ hf hgf) (packet_positive_center hψ hf hgf)

theorem exists_curl_reading (hg : G.IsConformal (fun _ => Δ)) (h3 : HasStressThreePoint G Δ)
    (hΔ : 0 < Δ) (hi : IsStressInsertion G Δ B T) (hw : Ward μ Δ T) :
    ∃ u, reading T u .diagonal ≠ 0 ∧ reading T u .diagonal + reading T u .shear = 0 := by
  obtain ⟨u, h, hu⟩ := curl_detector hg h3 hΔ hi
  exact ⟨u, hu.ne', reading_sum_zero hi hw h⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Response
end
