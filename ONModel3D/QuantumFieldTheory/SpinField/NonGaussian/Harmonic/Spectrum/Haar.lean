module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Generator
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Smooth

/-! Integrating the vanishing derivatives in both coordinate directions determines each bounded mass slice up to its Haar scalar. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum

open Filter MeasureTheory QFTInfra.Foundation NonzeroQFT Set
open Critical.Rotation (EnergyPoint Plane)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (coordinatePacketTransverse coordinatePacketTransverse_at_normal coordinateFieldMirror
    packetEnergyFourierKernel packetEnergyFourier)
open Pair (Mode profile axisPoint)
open scoped Topology InnerProductSpace ENNReal
variable {α : Type*} {f : Filter α} {v : α → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {η t s d : ℝ} {b : Mode}

open Complex (I)
variable {G : Point 2 → ℝ} {σ : Measure EnergyPoint}
variable {i : Fin 2} {r : ℝ} {y : Plane}
variable {M R : ℝ} {A : Set ℝ} {g : Plane → ℝ}

theorem Slice.along (h : Slice σ M) (i : Fin 2) (c : Plane) (r : ℝ)
    (hg : ContDiff ℝ 1 g) (hc : HasCompactSupport g) :
    (∫ y, g (c+r • basis i + y) ∂plane σ) = ∫ y, g (c+y) ∂plane σ := by
  have hμ := h.plane_local
  let p (s : ℝ) (y : Plane) := c+s • basis i+y
  let F := fun s => ∫ y, g (p s y) ∂plane σ
  obtain ⟨R,hR,hb⟩ := test_radius hc
  have hzero (t : ℝ) : HasDerivAt F 0 t := by
    let L := ‖c+t • basis i‖ + 1
    let U := {s : ℝ | ‖c+s • basis i‖ ≤ L}
    have ho : U ∈ 𝓝 t := by
      have hh : Continuous (fun s : ℝ => ‖c+s • basis i‖) := by fun_prop
      exact (hh.tendsto t).eventually (ge_mem_nhds (show ‖c+t • basis i‖ < L by simp [L]))
    have hd (s : ℝ) (y : Plane) : HasDerivAt (fun r => p r y) ((1:ℝ) • basis i) s :=
      (((hasDerivAt_id' s).smul_const (basis i)).const_add c).add_const y
    have he := path_deriv i hg hc p (fun _ _ => 1) (fun _ => by unfold p; fun_prop)
      continuous_const hd ho (measurableSet_le continuous_norm.measurable measurable_const)
      (h.plane_bound (R+L)) one_pos.le
    have hb' : ∀ᵐ y ∂plane σ, ∀ s ∈ U, p s y ∈ tsupport g → ‖y‖ ≤ R+L ∧ |(1:ℝ)| ≤ 1 := by
      refine .of_forall fun y s hs hy => ⟨?_,by simp⟩
      have ht := (norm_sub_le (p s y) (c+s • basis i)).trans (add_le_add (hb _ hy) hs)
      simpa [p] using ht
    have hv := he hb'
    simp only [one_mul,p,h.gradient i (c+t • basis i) hg hc] at hv
    exact hv
  have hh := is_const_of_deriv_eq_zero (fun t => (hzero t).differentiableAt)
    (fun t => (hzero t).deriv) r 0
  simpa only [F,p,zero_smul,add_zero] using hh

theorem Slice.translated (h : Slice σ M) (c : Plane) (hg : ContDiff ℝ 1 g)
    (hc : HasCompactSupport g) :
    (∫ y, g (c+y) ∂plane σ) = ∫ y, g y ∂plane σ := by
  have he : 0 + c 0 • basis 0 + c 1 • basis 1 = c := by
    ext j
    fin_cases j <;> simp [basis]
  have hh := (h.along 1 (0+c 0 • basis 0) (c 1) hg hc).trans (h.along 0 0 (c 0) hg hc)
  rw [he] at hh
  simpa only [zero_add] using hh

theorem Slice.invariant (h : Slice σ M) : (plane σ).IsAddLeftInvariant := by
  have hμ := h.plane_local
  refine ⟨fun c => ?_⟩
  have hc : Continuous (fun y : Plane => c+y) := continuous_const.add continuous_id
  have hi : IsFiniteMeasureOnCompacts ((plane σ).map (fun y => c+y)) := by
    refine ⟨fun K hK => ?_⟩
    rw [Measure.map_apply hc.measurable hK.measurableSet]
    exact ((Homeomorph.addLeft c).isCompact_preimage.mpr hK).measure_lt_top
  apply smooth_ext
  intro g hg hs
  rw [integral_map hc.measurable.aemeasurable hg.continuous.aestronglyMeasurable]
  exact h.translated c hg hs

theorem Slice.haar (h : Slice σ M) :
    ∃ c : NNReal, plane σ = c • volume := by
  have hμ := h.plane_local
  have hi := h.invariant
  exact ⟨_,Measure.isAddLeftInvariant_eq_smul _ _⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
