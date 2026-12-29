module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise.Coordinate
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Endpoint.TV
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Report.Signal
public import ONModel3D.StatisticalMechanics.PhaseDiagram.XY.FreeVolume

/-! The unit-noise Gaussian endpoint comparison is the matching error of the same annulus. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise

open Critical NonGaussian MeasureTheory ProbabilityTheory Filter
open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open StatisticalMechanics.FixedCenter.Five
open Stress.Fixed
open Stress.Fixed.Gap
open Stress.Fixed.Construction.Posterior (table output measurable_table)
open Stress.Fixed.Construction.Mesh
open scoped ENNReal ProbabilityTheory

local notation "Ω" => SpinConfiguration 2
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)

private def vectorRead (A : Finset Site) (σ : Ω) : ↥A → SpinSpace 2 :=
  fun i => (σ i.val).val

private theorem vector_measurable (A : Finset Site) : Measurable (vectorRead A) :=
  (continuous_pi fun i => (continuous_apply (i : ↥A).val).subtypeVal).measurable

private theorem gap_vector (P : Measure Ω) [IsProbabilityMeasure P] (A B : Finset Site) :
    tvDist (P.map fun σ => (vectorRead A σ,vectorRead B σ))
      ((P.map (vectorRead A)).prod (P.map (vectorRead B))) ≤ Height.Endpoint.gap P A B := by
  let f (η : Pattern 2 A) : ↥A → SpinSpace 2 := fun i => (η i).val
  let g (η : Pattern 2 B) : ↥B → SpinSpace 2 := fun i => (η i).val
  have hf : Measurable f := (continuous_pi fun i => (continuous_apply i).subtypeVal).measurable
  have hg : Measurable g := (continuous_pi fun i => (continuous_apply i).subtypeVal).measurable
  have hA := (continuous_read (N := 2) A).measurable
  have hB := (continuous_read (N := 2) B).measurable
  have hm : IsProbabilityMeasure (Height.Endpoint.jointSpins P A B) :=
    (Measure.isProbabilityMeasure_map_iff (hA.prodMk hB).aemeasurable).mpr inferInstance
  have hPa : IsProbabilityMeasure (P.map (read A)) :=
    (Measure.isProbabilityMeasure_map_iff hA.aemeasurable).mpr inferInstance
  have hPb : IsProbabilityMeasure (P.map (read B)) :=
    (Measure.isProbabilityMeasure_map_iff hB.aemeasurable).mpr inferInstance
  have hn : IsProbabilityMeasure (Height.Endpoint.separateSpins P A B) := by
    unfold Height.Endpoint.separateSpins
    infer_instance
  have hu := Stress.Fixed.Construction.Posterior.tvDist_map_le
    (Height.Endpoint.jointSpins P A B) (Height.Endpoint.separateSpins P A B) (hf.prodMap hg)
  rw [Height.Endpoint.jointSpins,Height.Endpoint.separateSpins,← Measure.map_prod_map _ _ hf hg,
    Measure.map_map (hf.prodMap hg) (hA.prodMk hB),
    Measure.map_map hf hA,Measure.map_map hg hB] at hu
  exact hu

theorem matching_le (s : ℕ) {I : Type} [Fintype I] {m : ℕ} (e : Fin m ≃ I × Fin 2)
    (S : I × Fin 2 → Observable) (a : Fin m → Site → SpinSpace 2)
    (hS : ∀ j σ, S (e j) σ = Report.signal 256 s a σ j) :
    ∃ π : ProbabilityMeasure (Pattern 2 (annulus 256 s)),
      IsAnnulusLaw 256 s π ∧ matchingError 256 s π gaussian a ≤
        Height.Endpoint.tv (XY.freeLaw betaChi (annulus 256 s)) S (shell s) (shell (256*s))/2 := by
  let Λ := annulus 256 s
  let π := patternLaw (N := 2) betaChi Λ 0
  let ν := XY.freeLaw betaChi Λ
  let fill := fillRegion Λ XY.aligned
  have hf : Continuous fill := continuous_fill Λ _
  have hfill : MeasurePreserving fill π.toMeasure ν.toMeasure := by
    refine ⟨hf.measurable,?_⟩
    change π.toMeasure.map fill = (volumeLaw betaChi Λ 0 XY.aligned).toMeasure
    rw [volumeLaw,ProbabilityMeasure.toMeasure_map]
  have hSc (i : I × Fin 2) : Continuous (S i) := by
    obtain ⟨j,rfl⟩ := e.surjective i
    rw [funext (hS j)]
    exact (continuous_apply j).comp (Report.signal_continuous 256 s a)
  let T (j : Fin m) (η : Pattern 2 Λ) := Report.signal 256 s a (fill η) j
  have hT (j : Fin m) : Continuous (T j) :=
    ((continuous_apply j).comp (Report.signal_continuous 256 s a)).comp hf
  let r := Stress.Fixed.Construction.Posterior.Precision.report T
  let P := π.toMeasure.prod (Heat.noise (Fin m))
  let Q := ν.toMeasure.prod (Grid.noise I)
  let φ := Prod.map fill (coordinates e)
  have hφ : MeasurePreserving φ P Q := hfill.prod (coordinates_preserving e)
  have hr : Measurable r :=
    Stress.Fixed.Construction.Posterior.Precision.measurable_report fun j => (hT j).measurable
  have hre : report 256 s a = r := by
    funext ω j
    obtain ⟨η,ξ⟩ := ω
    dsimp only [r]
    rw [Report.report_eq,Stress.Fixed.Construction.Posterior.Precision.report_apply,Pi.add_apply]
    change ξ j + _ = _ + ξ j
    have he : Report.signal 256 s a (fillRegion Λ (exterior 0) η) j =
        Report.signal 256 s a (fill η) j := by
      unfold Report.signal
      refine Finset.sum_congr rfl fun z hz => ?_
      have hh := Report.window_annulus 256 s hz
      simp only [fill,fillRegion,Λ,dite_eq_left hh]
    rw [he]
    exact add_comm _ _
  have hout (ω : Pattern 2 Λ × (Fin m → ℝ)) :
      coordinates e (r ω) = output S (φ ω) := by
    funext i
    obtain ⟨j,rfl⟩ := e.surjective i
    dsimp only [r]
    rw [coordinates_apply,Stress.Fixed.Construction.Posterior.Precision.report_apply]
    change T j ω.1 + ω.2 j = S (e j) (fill ω.1) + coordinates e ω.2 (e j)
    rw [coordinates_apply,hS]
  let u := Report.read (A := 256) (s := s) s
  let v := Report.read (A := 256) (s := s) (256*s)
  have hu := (Report.continuous_read (A := 256) (s := s) s).measurable
  have hv := (Report.continuous_read (A := 256) (s := s) (256*s)).measurable
  have hU : u = vectorRead (shell s) ∘ fill := by
    funext η i
    have hi := Report.near_shell (by decide : 1 ≤ 256) s i.property
    simp only [u,Report.read,spinAt,vectorRead,Function.comp_apply,fill,fillRegion,Λ,dite_eq_left hi]
  have hV : v = vectorRead (shell (256*s)) ∘ fill := by
    funext η i
    have hi := Report.far_shell (by decide : 1 ≤ 256) s i.property
    simp only [v,Report.read,spinAt,vectorRead,Function.comp_apply,fill,fillRegion,Λ,dite_eq_left hi]
  let κ := posterior π hT
  let κ' := (posterior ν hSc).comap (coordinates e) (coordinates e).measurable
  have hpost (y : Fin m → ℝ) : (κ y).map fill = κ' y := by
    have he : Stress.Fixed.Construction.Posterior.Precision.signal T =
        fun η => table S (fill η) ∘ e := by
      funext η j
      exact (hS j (fill η)).symm
    change (Heat.post π.toMeasure (Stress.Fixed.Construction.Posterior.Precision.signal T) 1 y).map fill =
      Heat.post ν.toMeasure (table S) 1 (coordinates e y)
    rw [he,post_coordinates]
    have h := post_map π.toMeasure hf.measurable
      (measurable_table (fun i => (hSc i).measurable)) (coordinates e y)
    rw [hfill.map_eq] at h
    exact h
  have hPoint (y : Fin m → ℝ) :
      tvDist ((κ y).map (fun η => (u η,v η))) (((κ y).map u).prod ((κ y).map v)) ≤
        Height.Endpoint.gap (κ' y) (shell s) (shell (256*s)) := by
    have hUV : (fun η => (u η,v η)) =
        (fun σ => (vectorRead (shell s) σ,vectorRead (shell (256*s)) σ)) ∘ fill := by
      rw [hU,hV]
      rfl
    rw [hUV,hU,hV,← Measure.map_map
      ((vector_measurable (shell s)).prodMk (vector_measurable (shell (256*s)))) hf.measurable,
      ← Measure.map_map (vector_measurable (shell s)) hf.measurable,
      ← Measure.map_map (vector_measurable (shell (256*s))) hf.measurable,hpost]
    exact gap_vector _ _ _
  let U := u ∘ (Prod.fst : Pattern 2 Λ × (Fin m → ℝ) → Pattern 2 Λ)
  let V := v ∘ (Prod.fst : Pattern 2 Λ × (Fin m → ℝ) → Pattern 2 Λ)
  let C := condDistrib (fun ω => (U ω,V ω)) r P
  let L := condDistrib U r P
  let M := condDistrib V r P
  have hc := conditional π hT (hu.prodMk hv)
  have hl := conditional π hT hu
  have hm := conditional π hT hv
  have hi : IsProbabilityMeasure (P.map r) :=
    (Measure.isProbabilityMeasure_map_iff hr.aemeasurable).mpr inferInstance
  have hvary := Report.variation_test C (L ×ₖ M)
  have hgap := Height.Endpoint.gap_kernel κ' (shell s) (shell (256*s))
  refine ⟨π,fun F => integral_patternLaw _ _ _ F,?_⟩
  rw [matchingError,hre]
  change (∫ y, tvDist (C y) ((L y).prod (M y))/2 ∂P.map r) ≤ _
  have he : (∫ y, Height.Endpoint.gap (κ' y) (shell s) (shell (256*s))/2 ∂P.map r) =
      Height.Endpoint.tv ν S (shell s) (shell (256*s))/2 := by
    rw [integral_div,integral_map_of_stronglyMeasurable hr hgap.1.stronglyMeasurable]
    unfold Height.Endpoint.tv
    have hQm := (Height.Endpoint.gap_kernel
      (Height.Endpoint.base ν fun i => (hSc i).measurable) (shell s) (shell (256*s))).1
    have hmap := integral_map_of_stronglyMeasurable (μ := P) hφ.measurable hQm.stronglyMeasurable
    rw [hφ.map_eq] at hmap
    refine congrArg (· / 2) ((integral_congr_ae (.of_forall fun ω => ?_)).trans hmap.symm)
    change Height.Endpoint.gap (Heat.post ν.toMeasure (table S) 1 (coordinates e (r ω))) _ _ =
      Height.Endpoint.gap (Heat.post ν.toMeasure (table S) 1 (output S (φ ω))) _ _
    rw [hout]
  rw [← he]
  have hInt := ((hvary.integrable (P.map r)).div_const 2)
  simp only [Kernel.prod_apply] at hInt
  refine integral_mono_ae hInt ((hgap.integrable _).div_const 2) ?_
  filter_upwards [hc,hl,hm] with y hy hy' hy''
  change C y = (κ.map (fun η => (u η,v η))) y at hy
  change L y = (κ.map u) y at hy'
  change M y = (κ.map v) y at hy''
  change tvDist (C y) ((L y).prod (M y))/2 ≤ _
  rw [hy,hy',hy'',Kernel.map_apply _ (hu.prodMk hv),Kernel.map_apply _ hu,Kernel.map_apply _ hv]
  exact div_le_div_of_nonneg_right (hPoint y) (by norm_num)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Eliminate.Origin.Match.Noise
