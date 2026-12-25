module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy.SpectralFrame
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.PacketCone
public import NonzeroQFT.RegularityPropagation

/-! The spectral measure of a homogeneous kernel in summable/laplacian.md. The
diagonal mirror continues the kernel in either oblique coordinate to a half
plane, which confines the momenta to the coordinate cone. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy

open MeasureTheory QFTInfra.Foundation Set
open QuantumFieldTheory.SpinField.Critical.Rotation
  (EnergyPoint Plane Slice Cross rightPlane support_cone spatialTrace)
open QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum (place Law undelay)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (packetEnergyFourier packetEnergyFourierKernel differentiableOn_integral_of_bounded_holomorphic)

variable {B : Point 2 → ℝ} {δ : ℝ}

/-- The Fourier-Laplace weight at a complex time. -/
def slant (δ : ℝ) (z : ℂ) (t : ℝ) (q : EnergyPoint) : ℂ :=
  Complex.exp (-(z * ((max q.1 0 : ℝ) : ℂ)) + Complex.I * (((δ+t) * q.2 0 : ℝ) : ℂ))

theorem slant_norm {z : ℂ} (hz : z ∈ rightPlane) (t : ℝ) (q : EnergyPoint) :
    ‖slant δ z t q‖ ≤ 1 := by
  change 0 < z.re at hz
  rw [slant,Complex.norm_exp,Real.exp_le_one_iff,Complex.add_re,Complex.neg_re,
    Complex.re_mul_ofReal,Complex.re_mul_ofReal,Complex.I_re,zero_mul,add_zero,neg_nonpos]
  exact mul_nonneg hz.le (le_max_right _ _)

theorem slant_continuous (δ : ℝ) :
    Continuous fun w : (ℂ × ℝ) × EnergyPoint => slant δ w.1.1 w.1.2 w.2 := by
  unfold slant
  fun_prop

theorem Homogeneous.slice (h : Homogeneous B) (hδ : 0 < δ) :
    Nonempty (Slice rightPlane fun s t => (B ![δ+(s+t)/2,(s-t)/2,0] : ℂ)) := by
  obtain ⟨ρ,hρ,he⟩ := h.diagonal_time.spectrum hδ
  have hm (z : ℂ) (t : ℝ) : AEStronglyMeasurable (slant δ z t) ρ.toMeasure :=
    ((slant_continuous δ).comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
      (f := fun q => slant δ ((z,t) : ℂ × ℝ).1 ((z,t) : ℂ × ℝ).2 q)
  have ho : IsOpen rightPlane := isOpen_lt continuous_const Complex.continuous_re
  refine ⟨⟨fun z t => ∫ q, slant δ z t q ∂ρ.toMeasure,ρ.toMeasure.real univ,measureReal_nonneg,
    ?_,fun t => ?_,fun z hz t => ?_,fun s hs t => ?_⟩⟩
  · refine continuousOn_of_dominated (F := fun (w : ℂ × ℝ) q => slant δ w.1 w.2 q)
      (bound := fun _ => 1) (fun w _ => hm _ _)
      (fun w hw => .of_forall fun q => slant_norm hw.1 _ _) (integrable_const _)
      (.of_forall fun q => Continuous.continuousOn ?_)
    exact (slant_continuous δ).comp (continuous_id.prodMk continuous_const)
  · refine differentiableOn_integral_of_bounded_holomorphic ho (B := 1) (fun q => ?_)
      (fun z _ => hm z t) fun z hz q => slant_norm hz t q
    unfold slant
    fun_prop
  · simpa using norm_integral_le_of_norm_le_const (μ := ρ.toMeasure)
      (.of_forall fun q => slant_norm (δ := δ) hz t q)
  · have hh := he s (le_of_lt hs) (EuclideanSpace.single 0 (δ+t))
    have hv : diagonalKernel B (δ+s) (EuclideanSpace.single 0 (δ+t)) =
        B ![δ+(s+t)/2,(s-t)/2,0] := by
      unfold diagonalKernel
      congr 1
      funext i
      fin_cases i
      · simp
        ring
      · simp
      · simp
    rw [← hv,← hh,packetEnergyFourier]
    refine integral_congr_ae ?_
    filter_upwards [hρ] with q hq
    rw [slant,packetEnergyFourierKernel,max_eq_left hq]
    congr 2
    · push_cast
      ring
    · simp [EuclideanSpace.inner_single_right]

theorem Homogeneous.cross (h : Homogeneous B) (hδ : 0 < δ) :
    Cross rightPlane fun s t => (B ![δ+(s+t)/2,(s-t)/2,0] : ℂ) := by
  refine ⟨h.slice hδ,?_⟩
  have he : Function.swap (fun s t => (B ![δ+(s+t)/2,(s-t)/2,0] : ℂ)) =
      fun s t => (B ![δ+(s+t)/2,(s-t)/2,0] : ℂ) := by
    funext s t
    change (B ![δ+(t+s)/2,(t-s)/2,0] : ℂ) = _
    rw [← h.second,add_comm t s,show -((t-s)/2) = (s-t)/2 by ring]
  rw [he]
  exact h.slice hδ

/-- A homogeneous reflection positive kernel is the Fourier-Laplace transform of a
positive measure on the coordinate cone. -/
theorem law (h : Homogeneous B) : ∃ σ, Law B σ := by
  apply undelay
  intro d hd
  obtain ⟨ρ,hρ,he⟩ := h.time.spectrum hd
  refine ⟨ρ,Filter.mem_of_superset ρ.toMeasure.support_mem_ae
    (support_cone hρ fun i => ⟨0,_,le_rfl,h.cross hd,?_⟩),he⟩
  intro s t hs ht
  rw [spatialTrace,he _ (by positivity),place_vector]
  fin_cases i
  · simp
  · simpa using (h.exchange _ _ _).symm

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Energy
end
