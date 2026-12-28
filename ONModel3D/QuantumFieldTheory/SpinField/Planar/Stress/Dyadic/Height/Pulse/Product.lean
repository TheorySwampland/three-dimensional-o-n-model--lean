module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Pulse.Joint

/-! # Separating the two cubes of doses

Only the squared testing gap needs to be measurable. On each
fiber one of the two white information terms is constant. This
allows us to use its one-dimensional family of integral bounds
without an extra measurability hypothesis on the entropy. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block

open MeasureTheory ProbabilityTheory QFTInfra.Foundation
open Critical NonGaussian Posterior
open StatisticalMechanics InformationTheory
open StatisticalMechanics.LayerBridge.Exterior (read continuous_read)
open Gap.Report (Test)
open Height.Minimum Height.Distance
open scoped ProbabilityTheory ENNReal


variable {n : ℕ}

theorem append_preserving (n : ℕ) :
    MeasurePreserving (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2)
      (volume.prod volume) volume := by
  let c := fun _ : Fin n ⊕ Fin n => ℝ
  let e := MeasurableEquiv.sumPiEquivProdPi c
  let m : Fin n ⊕ Fin n ≃ Fin (n+n) := finSumFinEquiv
  let g := MeasurableEquiv.arrowCongr' m (MeasurableEquiv.refl ℝ)
  have he : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) =
      g ∘ e.symm := by
    funext p
    refine funext (Fin.addCases (fun i => ?_) (fun i => ?_))
    · change Fin.append p.1 p.2 (Fin.castAdd n i) =
        e.symm p (finSumFinEquiv.symm (Fin.castAdd n i))
      rw [Fin.append_left,finSumFinEquiv_symm_apply_castAdd]
      rfl
    · change Fin.append p.1 p.2 (Fin.natAdd n i) =
        e.symm p (finSumFinEquiv.symm (Fin.natAdd n i))
      rw [Fin.append_right,finSumFinEquiv_symm_apply_natAdd]
      rfl
  rw [he]
  exact (volume_preserving_arrowCongr' m (MeasurableEquiv.refl ℝ)
    (MeasurePreserving.id _)).comp (volume_measurePreserving_sumPiEquivProdPi_symm c)

theorem append_mem {u v : Fin n → ℝ} :
    Fin.append u v ∈ cube (Fin (n+n)) ↔ u ∈ cube (Fin n) ∧ v ∈ cube (Fin n) := by
  rw [mem_cube,mem_cube,mem_cube]
  constructor
  · intro h
    exact ⟨fun i => by simpa only [Fin.append_left] using h (Fin.castAdd n i),
      fun i => by simpa only [Fin.append_right] using h (Fin.natAdd n i)⟩
  rintro ⟨hu,hv⟩
  refine Fin.addCases (fun i => ?_) (fun i => ?_)
  · rw [Fin.append_left]
    exact hu i
  rw [Fin.append_right]
  exact hv i

theorem append_integral {f : (Fin (n+n) → ℝ) → ℝ≥0∞} (hf : Measurable f) :
    (∫⁻ q in cube (Fin (n+n)), f q) =
      ∫⁻ u in cube (Fin n), ∫⁻ v in cube (Fin n), f (Fin.append u v) := by
  have hp := append_preserving n
  have hc : (fun p : (Fin n → ℝ) × (Fin n → ℝ) => Fin.append p.1 p.2) ⁻¹'
      cube (Fin (n+n)) = cube (Fin n) ×ˢ cube (Fin n) := Set.ext fun _ => append_mem
  have he := (hp.restrict_preimage (measurable_cube _)).lintegral_comp hf
  rw [hc,← Measure.prod_restrict] at he
  exact he.symm.trans (lintegral_prod _ (hf.comp hp.measurable).aemeasurable)

theorem append_estimate {f : (Fin (n+n) → ℝ) → ℝ≥0∞} (hf : Measurable f)
    {F G : (Fin n → ℝ) → ℝ≥0∞} {C : ℝ≥0∞}
    (hF : (∫⁻ u in cube (Fin n), F u) ≤ C)
    (hG : (∫⁻ v in cube (Fin n), G v) ≤ C)
    (h : ∀ u ∈ cube (Fin n), ∀ v ∈ cube (Fin n),
      f (Fin.append u v) ≤ 2 * (C + F u + G v)) :
    (∫⁻ q in cube (Fin (n+n)), f q) ≤ 2 * (C + C + C) := by
  rw [append_integral hf]
  have ht : (2:ℝ≥0∞) ≠ ⊤ := by norm_num
  calc
    _ ≤ ∫⁻ u in cube (Fin n), 2 * (C + F u + C) := by
      refine setLIntegral_mono' (measurable_cube _) fun u hu => ?_
      refine (setLIntegral_mono' (measurable_cube _) (h u hu)).trans ?_
      rw [lintegral_const_mul' _ _ ht,lintegral_add_left measurable_const,
        setLIntegral_const,volume_cube,mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add le_rfl hG) (by simp)
    _ ≤ _ := by
      rw [lintegral_const_mul' _ _ ht,lintegral_add_right _ measurable_const,
        lintegral_add_left measurable_const,setLIntegral_const,volume_cube,mul_one]
      exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add le_rfl hF) le_rfl) (by simp)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Root.Block
end
