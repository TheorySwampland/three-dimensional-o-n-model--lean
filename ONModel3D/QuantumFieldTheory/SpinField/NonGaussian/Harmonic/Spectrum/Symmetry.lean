module

public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Rapidity
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum.Transform

/-! The imaginary rapidities are Euclidean rotations. Continuing their common reading along the real axis and using transform uniqueness gives invariance under finite boosts. -/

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

def Radial (G : Point 2 → ℝ) : Prop :=
  ∀ X : Point 2, G X = G (axisPoint (Magnetic.length X))

theorem Radial.eq (h : Radial G) {X Y : Point 2} (he : Magnetic.length X = Magnetic.length Y) :
    G X = G Y := (h X).trans (by rw [he,← h Y])

theorem Law.real_wave (h : Law G σ) (hr : Radial G) (ht : 0 < t) (i : Fin 2)
    (y : Plane) (r : ℝ) :
    (∫ q, packetEnergyFourierKernel t y (boost i r q) ∂σ) = (G (place t y) : ℂ) := by
  have hm : Tendsto (fun x : ℝ => (x:ℂ)*I) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · have hlim := (Complex.continuous_ofReal.mul (continuous_const (y := I))).tendsto (0:ℝ)
      simpa using! hlim.mono_left (nhdsWithin_le_nhds (s := {(0:ℝ)}ᶜ))
    filter_upwards [self_mem_nhdsWithin] with x hx
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hx) Complex.I_ne_zero
  have hc := isPreconnected_range Complex.continuous_ofReal
  have hu : ∀ᶠ x in 𝓝[≠] (0:ℝ), 0 < turnTime i x t y := by
    have hc' : Continuous (fun x => turnTime i x t y) := by unfold turnTime; fun_prop
    exact eventually_nhdsWithin_of_eventually_nhds
      ((hc'.tendsto 0).eventually (lt_mem_nhds (by simpa [turnTime] using ht)))
  simp_rw [← wave_real]
  refine (h.rapidity ht i y).eqOn_of_preconnected_of_frequently_eq
    (analyticOnNhd_const (v := (G (place t y) : ℂ))) hc
    (show (0:ℂ) ∈ range Complex.ofReal from ⟨0,Complex.ofReal_zero⟩)
    (hm.frequently ?_) (mem_range_self r)
  apply Eventually.frequently
  filter_upwards [hu] with x hx
  simp only [wave_imag,h.represent _ hx,hr.eq (turn_length i x t y)]

theorem Law.boost_eq (h : Law G σ) (hr : Radial G) (i : Fin 2) (r : ℝ) :
    σ.map (boost i r) = σ := by
  refine h.map_eq (continuous_boost i r).measurable ?_ ?_ (fun _ ht y => h.real_wave hr ht i y r)
  · filter_upwards [h.cone,energy h.cone] with q hq hp
    exact (mul_nonneg (cosh_gap r).le hp).trans (energy_bound i r hq)
  refine (h.integrable (cosh_gap r)).mono' (by fun_prop) ?_
  filter_upwards [h.cone] with q hq
  rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,neg_le_neg_iff,one_mul]
  exact energy_bound i r hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Harmonic.Spectrum
end
