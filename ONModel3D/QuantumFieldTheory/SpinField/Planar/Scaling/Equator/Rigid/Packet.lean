module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.Rotation.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Energy
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-! Extension of the spectral cone from compact words to every
reflection vector. Apply the parallelogram identity to the measures
themselves. At a given Borel set the error is at most twice the square
of the Hilbert-space distance to the compact word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Packet

open Critical Critical.Rotation Filter MeasureTheory NonzeroQFT Set
open NonGaussian.Harmonic.Spectrum (energy kernel_norm)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (coordinateFieldMirror packetEnergyFourier
  packetEnergyFourierKernel packetEnergyFourier_injective)
open scoped Topology InnerProductSpace

variable {N : ℕ+} {M : MomentFamily N} {i : Fin 3}
    {σ τ ρ κ : FiniteMeasure EnergyPoint}

def Positive (σ : FiniteMeasure EnergyPoint) := ∀ᵐ q ∂σ.toMeasure, 0 ≤ q.1

private theorem add_positive (hs : Positive σ) (ht : Positive τ) : Positive (σ + τ) := by
  simp only [Positive, FiniteMeasure.toMeasure_add, ae_add_measure_iff]
  exact ⟨hs, ht⟩

private theorem integrable (hs : Positive σ) {t : ℝ} (ht : 0 ≤ t) (y : Plane) :
    Integrable (packetEnergyFourierKernel t y) σ.toMeasure := by
  refine (integrable_const (1 : ℝ)).mono' (by unfold packetEnergyFourierKernel; fun_prop) ?_
  filter_upwards [hs] with q hq
  rw [kernel_norm]
  exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr (mul_nonneg ht hq))

private theorem add (hs : Positive σ) (hu : Positive τ) {t : ℝ} (ht : 0 ≤ t) (y : Plane) :
    packetEnergyFourier (σ + τ) t y =
      packetEnergyFourier σ t y + packetEnergyFourier τ t y :=
  integral_add_measure (integrable hs ht y) (integrable hu ht y)

variable (h : Reflected M (coordinateFieldMirror i))

structure Represents (x : h.gram.Space) (σ : FiniteMeasure EnergyPoint) : Prop where
  positive : Positive σ
  coeff : ∀ t : ℝ, 0 ≤ t → ∀ y : Plane, packetEnergyFourier σ t y = coefficient h x t y

theorem exists_measure (x : h.gram.Space) : ∃ σ, Represents h x σ := by
  obtain ⟨ρ, hp, hc⟩ := exists_spectrum h x
  exact ⟨ρ, hp, hc⟩

variable {h} {x z : h.gram.Space}

theorem Represents.mass (hs : Represents h x σ) : σ.toMeasure.real univ = ‖x‖ ^ 2 := by
  have he := hs.coeff 0 le_rfl 0
  have hz : orbit h 0 0 x = x := realOrbit_zero h x
  rw [coefficient, hz, inner_self_eq_norm_sq_to_K] at he
  simpa [packetEnergyFourier, packetEnergyFourierKernel, measureReal_def, ← Complex.ofReal_pow] using
    congrArg Complex.re he

theorem parallelogram (hs : Represents h (x + z) σ) (ht : Represents h (x - z) τ)
    (hr : Represents h x ρ) (hk : Represents h z κ) :
    σ + τ = ρ + κ + (ρ + κ) := by
  have hu := add_positive hr.positive hk.positive
  refine packetEnergyFourier_injective _ _ (add_positive hs.positive ht.positive)
    (add_positive hu hu) ?_
  intro t ht' y
  rw [add hs.positive ht.positive ht', add hu hu ht', add hr.positive hk.positive ht',
    hs.coeff _ ht', ht.coeff _ ht', hr.coeff _ ht', hk.coeff _ ht']
  simp only [coefficient, map_add, map_sub, inner_add_left, inner_add_right, inner_sub_left,
    inner_sub_right]
  abel

theorem Represents.estimate (hs : Represents h x σ) (ht : Represents h z τ)
    {B : Set EnergyPoint} (hz : τ.toMeasure B = 0) :
    σ.toMeasure.real B ≤ 2 * ‖x - z‖ ^ 2 := by
  obtain ⟨ρ, hr⟩ := exists_measure h (x - z)
  obtain ⟨κ, hk⟩ := exists_measure h (z - (x - z))
  have hp := parallelogram (x := z) (z := x - z)
    (σ := σ) (by rw [add_sub_cancel]; exact hs) hk ht hr
  have he := congrArg (fun μ : FiniteMeasure EnergyPoint => μ.toMeasure.real B) hp
  have ha (p q : FiniteMeasure EnergyPoint) :
      (p + q).toMeasure.real B = p.toMeasure.real B + q.toMeasure.real B :=
    measureReal_add_apply (measure_ne_top _ _) (measure_ne_top _ _)
  rw [ha, ha, ha] at he
  have h0 : τ.toMeasure.real B = 0 := by simp [measureReal_def, hz]
  have hu := measureReal_mono (μ := ρ.toMeasure) (subset_univ B)
  rw [hr.mass] at hu
  have hn : 0 ≤ κ.toMeasure.real B := measureReal_nonneg
  linarith only [he, h0, hu, hn]

theorem Represents.in_cone (hs : Represents h x σ) (hm : JointMirrors M) :
    ∀ᵐ q ∂σ.toMeasure, q ∈ coordinateSpectralCone := by
  let B := coordinateSpectralConeᶜ
  let U := {z : h.gram.Space | σ.toMeasure.real B ≤ 2 * ‖x - z‖ ^ 2}
  have hc : IsClosed U := isClosed_le continuous_const (by fun_prop)
  have hu : Set.range (polynomial h) ⊆ U := by
    rintro _ ⟨c, rfl⟩
    obtain ⟨τ, ht, he⟩ := compact_spectrum h hm c
    have hb : ∀ᵐ q ∂τ.toMeasure, q ∈ coordinateSpectralCone :=
      mem_of_superset τ.toMeasure.support_mem_ae ht
    exact hs.estimate ⟨energy hb, fun t ht y => (he t ht y).symm⟩ (ae_iff.mp hb)
  have hv : σ.toMeasure.real B ≤ 2 * ‖x - x‖ ^ 2 :=
    closure_minimal hu hc ((dense_compact_words h) x)
  rw [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero] at hv
  exact ae_iff.mpr ((measureReal_eq_zero_iff (measure_ne_top σ.toMeasure B)).mp (le_antisymm hv measureReal_nonneg))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Packet
end
