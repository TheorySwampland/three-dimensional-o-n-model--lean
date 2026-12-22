module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Symmetry

/-! Spatial rotations put the full Euclidean momentum norm below the energy and determine the nonnegative mass. -/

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

def rotate (T : Plane ≃ₗᵢ[ℝ] Plane) (q : EnergyPoint) : EnergyPoint := (q.1,T q.2)

@[fun_prop] theorem continuous_rotate (T : Plane ≃ₗᵢ[ℝ] Plane) : Continuous (rotate T) := by
  unfold rotate
  fun_prop

theorem Law.rotate_eq (h : Law G σ) (hr : Radial G) (T : Plane ≃ₗᵢ[ℝ] Plane) :
    σ.map (rotate T) = σ := by
  refine h.map_eq (continuous_rotate T).measurable (energy h.cone) (h.integrable one_pos) ?_
  intro t ht y
  have hl : Magnetic.length (place t (T.symm y)) = Magnetic.length (place t y) := by
    apply (sq_eq_sq₀ (a := Magnetic.length (place t (T.symm y)))
      (b := Magnetic.length (place t y)) (norm_nonneg _) (norm_nonneg _)).mp
    rw [place_sq,place_sq,T.symm.norm_map]
  rw [← hr.eq hl,← h.represent _ ht]
  simp only [rotate,packetEnergyFourierKernel,LinearIsometryEquiv.inner_map_eq_flip]

theorem Law.light_cone (h : Law G σ) (hr : Radial G) : ∀ᵐ q ∂σ, ‖q.2‖ ≤ q.1 := by
  filter_upwards [σ.support_mem_ae] with q hq
  let y : Plane := EuclideanSpace.single 0 ‖q.2‖
  let T := (Submodule.span ℝ ({q.2 - y} : Set Plane))ᗮ.reflection
  have ht : T q.2 = y := Submodule.reflection_sub (by simp [y])
  have he : rotate T ⁻¹' coordinateSpectralCone ∈ ae σ := by
    apply (ae_map_iff (continuous_rotate T).measurable.aemeasurable
      isClosed_coordinateSpectralCone.measurableSet).mp
    rw [h.rotate_eq hr T]
    exact h.cone
  have hf : rotate T q ∈ coordinateSpectralCone := Measure.support_subset_of_isClosed
    (isClosed_coordinateSpectralCone.preimage (continuous_rotate T)) he hq
  simpa [rotate,ht,y] using hf 0

def mass (q : EnergyPoint) := Real.sqrt (q.1^2 - ‖q.2‖^2)

@[fun_prop] theorem continuous_mass : Continuous mass := by unfold mass; fun_prop

@[simp] theorem mass_nonneg (q : EnergyPoint) : 0 ≤ mass q := Real.sqrt_nonneg _

theorem mass_boost (i : Fin 2) (r : ℝ) (q : EnergyPoint) :
    mass (boost i r q) = mass q := by rw [mass,invariant_sq,mass]

theorem mass_sq {q : EnergyPoint} (hq : ‖q.2‖ ≤ q.1) :
    (mass q)^2 + ‖q.2‖^2 = q.1^2 := by
  rw [mass,Real.sq_sqrt (sub_nonneg.mpr (pow_le_pow_left₀ (norm_nonneg _) hq 2))]
  ring

theorem energy_le {q : EnergyPoint} (hq : ‖q.2‖ ≤ q.1) :
    q.1 ≤ mass q + ‖q.2‖ := by
  nlinarith [mass_sq hq,mass_nonneg q,norm_nonneg q.2]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
