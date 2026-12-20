module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Chart
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction.HalfTranslation
public import OSReconstruction.SCV.DistributionalUniqueness

/-! A common translation preserves the pointwise density on every
coordinate chart. Compare the two distributions on compact tests
inside the chart and use continuity there. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum

open QFTInfra.Foundation MeasureTheory
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Reconstruction
open QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation

variable {N : ℕ+} {n : ℕ} {M : MomentFamily N} {d : Kernel N}

theorem chart_add (v : Point 2) {x : Config 2 n} (hx : x ∈ chart n) :
    (fun i => x i + v) ∈ chart n := by
  obtain ⟨a,ha⟩ := hx
  refine ⟨a,fun i j hij => ha ?_⟩
  exact add_right_cancel (show x i a + v a = x j a + v a from hij)

theorem chart_density_test (hd : ChartDensity M d) (l : Fin n → Fin N)
    (f : Test 2 n) (hc : HasCompactSupport ⇑f) (hs : tsupport ⇑f ⊆ chart n) :
    Integrable (fun x => (d n l x : ℂ) * f x) ∧
      M n l f = ∫ x, (d n l x : ℂ) * f x := by
  have hr := (hd.represents (throughWord l) n).2.2.2
  simp only [throughWord_self] at hr
  apply hr f hc
  refine Set.disjoint_left.mpr ?_
  rintro x hx ⟨i,j,hij,he⟩
  exact hij (chart_injective (hs hx) he)

theorem chart_translate (hd : ChartDensity M d) (ht : TranslationInvariant M)
    (l : Fin n → Fin N) (v : Point 2) {x : Config 2 n} (hx : x ∈ chart n) :
    d n l (fun i => x i + v) = d n l x := by
  let a : Config 2 n := fun _ => v
  let F (y : Config 2 n) := (d n l y : ℂ)
  have hc : ContinuousOn F (chart n) :=
    Complex.continuous_ofReal.comp_continuousOn (hd.continuous n l)
  have he : Set.EqOn (fun y => F (y+a)) F (chart n) := by
    apply SCV.eqOn_open_of_compactSupport_schwartz_integral_eq_of_continuousOn
      (chart_open n) (hc.comp (continuous_id.add continuous_const).continuousOn
        (fun _ hy => chart_add v hy)) hc
    intro f hf hs
    let g := f.compSubConstCLM ℂ a
    have hg : HasCompactSupport ⇑g := hf.comp_homeomorph (Homeomorph.subRight a)
    have hgs : tsupport ⇑g ⊆ chart n := by
      intro y hy
      have hm : y-a ∈ tsupport ⇑f :=
        tsupport_comp_subset_preimage ⇑f (Homeomorph.subRight a).continuous hy
      have ha := chart_add v (hs hm)
      change y-a+a ∈ chart n at ha
      rwa [sub_add_cancel] at ha
    have htr : M n l g = M n l f := ht n l (-v) f g fun y => by
      rw [show g = f.compSubConstCLM ℂ a from rfl,SchwartzMap.compSubConstCLM_apply,sub_eq_add_neg]
      rfl
    have : Measure.IsAddHaarMeasure (volume : Measure (Config 2 n)) :=
      Measure.instIsAddHaarMeasureForallVolumeOfMeasurableAddOfSigmaFinite
    calc
      _ = ∫ y, F (y+a) * g (y+a) := by
        apply integral_congr_ae
        filter_upwards with y
        simp only [g,SchwartzMap.compSubConstCLM_apply,add_sub_cancel_right]
        rfl
      _ = ∫ y, F y * g y :=
        (measurePreserving_add_right volume a).integral_comp
          (Homeomorph.addRight a).toMeasurableEquiv.measurableEmbedding (fun y => F y * g y)
      _ = _ := (chart_density_test hd l g hg hgs).2.symm.trans
        (htr.trans (chart_density_test hd l f hf hs).2)
  exact Complex.ofReal_injective (he hx)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Critical.Vacuum
end
