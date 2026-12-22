module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Cone

/-! Restrictions to bounded sets of masses preserve the boost identities. Weighting by energy gives a locally finite momentum marginal. -/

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

structure Slice (σ : Measure EnergyPoint) (M : ℝ) : Prop where
  nonneg : 0 ≤ M
  cone : ∀ᵐ q ∂σ, ‖q.2‖ ≤ q.1
  upper : ∀ᵐ q ∂σ, mass q ≤ M
  bounded : ∀ r : ℝ, σ {q | q.1 ≤ r} < ∞
  boost_eq : ∀ i r, σ.map (boost i r) = σ

theorem Law.slice (h : Law G σ) (hr : Radial G) (hM : 0 ≤ M)
    (hA : MeasurableSet A) (ha : A ⊆ Iic M) : Slice (σ.restrict (mass ⁻¹' A)) M where
  nonneg := hM
  cone := ae_restrict_of_ae (h.light_cone hr)
  upper := by
    filter_upwards [ae_restrict_mem (continuous_mass.measurable hA)] with q hq
    exact ha hq
  bounded r := (Measure.restrict_le_self _).trans_lt (h.bounded r)
  boost_eq i r := by
    have he := Measure.restrict_map (μ := σ) (continuous_boost i r).measurable
      (continuous_mass.measurable hA)
    rw [h.boost_eq hr i r,show boost i r ⁻¹' (mass ⁻¹' A) = mass ⁻¹' A by
      ext q; simp [mass_boost]] at he
    exact he.symm

def energyWeight (q : EnergyPoint) := ENNReal.ofReal q.1
def plane (σ : Measure EnergyPoint) : Measure Plane := (σ.withDensity energyWeight).map Prod.snd

@[fun_prop] theorem measurable_energyWeight : Measurable energyWeight := by
  unfold energyWeight
  fun_prop

theorem Slice.control (h : Slice σ M) :
    ∀ᵐ q ∂σ, 0 ≤ q.1 ∧ q.1 ≤ M + ‖q.2‖ := by
  filter_upwards [h.cone,h.upper] with q hq hu
  exact ⟨(norm_nonneg _).trans hq,(energy_le hq).trans (by gcongr)⟩

theorem Slice.plane_bound (h : Slice σ M) (R : ℝ) :
    plane σ {y | ‖y‖ ≤ R} < ∞ := by
  rw [plane,Measure.map_apply measurable_snd (measurableSet_le (by fun_prop) measurable_const),
    withDensity_apply _ (measurable_snd (measurableSet_le (by fun_prop) measurable_const))]
  let S : Set EnergyPoint := {q | q.1 ≤ M+R}
  have hs : MeasurableSet S := measurableSet_le measurable_fst measurable_const
  have hl : (∫⁻ _ in S, ENNReal.ofReal (M+R) ∂σ) < ∞ := by
    rw [setLIntegral_const]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (h.bounded _)
  rw [← lintegral_indicator hs] at hl
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) (lt_of_le_of_lt
    (MeasureTheory.lintegral_mono' Measure.restrict_le_self le_rfl) hl)
  filter_upwards [ae_restrict_of_ae h.control,
    ae_restrict_mem (measurable_snd (measurableSet_le (by fun_prop) measurable_const))]
      with q hq hu
  have he : q.1 ≤ M+R := hq.2.trans (add_le_add_right hu M)
  rw [indicator_of_mem (show q ∈ S from he)]
  exact ENNReal.ofReal_le_ofReal he

theorem Slice.plane_local (h : Slice σ M) : IsLocallyFiniteMeasure (plane σ) := by
  refine ⟨fun y => ⟨{p | ‖p‖ ≤ ‖y‖+1},?_,h.plane_bound _⟩⟩
  exact (continuous_norm.tendsto y).eventually (ge_mem_nhds (by simp))

theorem Slice.plane_integral (h : Slice σ M) (hg : Continuous g) :
    (∫ y, g y ∂plane σ) = ∫ q, q.1 * g q.2 ∂σ := by
  rw [plane,integral_map measurable_snd.aemeasurable hg.aestronglyMeasurable,
    integral_withDensity_eq_integral_toReal_smul measurable_energyWeight
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [h.control] with q hq
  rw [energyWeight,ENNReal.toReal_ofReal hq.1,smul_eq_mul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
