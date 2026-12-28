module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Tube
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Reflection
import NonzeroQFT.RegularityPropagation

/-! Continue the three spectral integrals in the transverse direction.
The same exponential moment used for the real derivatives bounds the
complex modes on a common disk about the self-dual point. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum

open Filter MeasureTheory Metric Branch
open scoped Topology
open ConstructiveQFT.Model.Ising3D.ScalingLimit (differentiableOn_integral_of_bounded_holomorphic)

/-- Physical four-point value at normalized log-odds coordinate `z`.
The conjugate coordinate is implicit in the Legendre expansion. -/
def physical (ν : Spectrum) (Δ : ℝ) (z : ℂ) (g : Sector) : ℝ :=
  (if g = .singlet then physicalMode Δ z (0, 0) else 0) +
    ∫ x, physicalMode Δ z x ∂ν g

/-- Continue the transverse component of the log-odds coordinate. -/
def extension (ν : Spectrum) (Δ : ℝ) (g : Sector) (t : ℝ) (w : ℂ) : ℂ :=
  (if g = .singlet then wave Δ (left t w) (right t w) (0, 0) else 0) +
    ∫ x, wave Δ (left t w) (right t w) x ∂ν g

theorem extension_physical (ν : Spectrum) (Δ : ℝ) (g : Sector) (t u : ℝ)
    (h : Regular (left t u)) :
    extension ν Δ g t u = ↑(physical ν Δ (left t u) g) := by
  simp only [extension, physical, right_real, h.wave_physical, integral_complex_ofReal, Complex.ofReal_add]
  split <;> simp

theorem extension_split (ν : Spectrum) (Δ : ℝ) (g : Sector) (a b : ℝ) :
    extension ν Δ g ((a + b) / 2) (-Complex.I * ↑((a - b) / 2)) =
      ↑(radial ν Δ (a, b) g) := by
  simp only [extension, radial, amplitude, left_split, right_split, wave_real,
    integral_complex_ofReal, Complex.ofReal_add]
  split <;> simp

variable {ν : Spectrum}

/-- Tilt the spectral measure to a finite one. On its support the
opposite tilt makes all the holomorphic integrands uniformly bounded. -/
private theorem integral_holomorphic (hs : Supported ν) (g : Sector)
    {Δ ε t : ℝ} (hi : Integrable (fun x => Real.exp (ε * x.1)) (ν g))
    {U : Set ℂ} (ho : IsOpen U)
    (hU : ∀ w ∈ U, Tube Δ ε (left t w) ∧ Tube Δ ε (right t w)) :
    DifferentiableOn ℂ (fun w => ∫ x, wave Δ (left t w) (right t w) x ∂ν g) U := by
  let S := {x : ℝ × ℕ | (x.2 : ℝ) ≤ x.1}
  have hm : MeasurableSet S := measurableSet_le
    ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp measurable_snd) measurable_fst
  let density := fun x : ℝ × ℕ => ENNReal.ofReal (Real.exp (ε * x.1))
  let μ := (ν g).withDensity density
  have hμ : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal hi.2
  let f := fun w : ℂ => S.indicator fun x : ℝ × ℕ =>
    (Real.exp (-(ε * x.1)) : ℂ) * wave Δ (left t w) (right t w) x
  have he (w : ℂ) : (∫ x, f w x ∂μ) = ∫ x, wave Δ (left t w) (right t w) x ∂ν g := by
    have hdm : Measurable density := by unfold density; fun_prop
    rw [integral_withDensity_eq_integral_toReal_smul hdm
      (.of_forall fun _ => ENNReal.ofReal_lt_top)]
    refine integral_congr_ae ?_
    filter_upwards [hs.spin g] with x hx
    have hx' : x ∈ S := hx
    simp only [density, f, Set.indicator_of_mem hx', ENNReal.toReal_ofReal (Real.exp_nonneg _),
      Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, Complex.ofReal_one, one_mul]
  simp_rw [← he]
  apply differentiableOn_integral_of_bounded_holomorphic (μ := μ) (H := f) (B := Real.exp 2) ho
  · intro x
    by_cases hx : x ∈ S
    · simp only [f, Set.indicator_of_mem hx]
      exact (wave_holomorphic hU x).const_mul _
    · simp only [f, Set.indicator_of_notMem hx]
      exact differentiableOn_const _
  · intro w _
    have hd : Measurable (fun x : ℝ × ℕ => (Real.exp (-(ε * x.1)) : ℂ)) := by fun_prop
    exact ((hd.mul (wave_measurable Δ (left t w) (right t w))).indicator hm).aestronglyMeasurable
  · intro w hw x
    by_cases hx : x ∈ S
    · rw [show f w x = _ from Set.indicator_of_mem hx _, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      refine (mul_le_mul_of_nonneg_left (wave_bound (hU w hw).1 (hU w hw).2 x hx)
        (Real.exp_nonneg _)).trans_eq ?_
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
    · simp only [f, Set.indicator_of_notMem hx, norm_zero]
      exact Real.exp_nonneg _

theorem Room.extension_holomorphic (h : Room ν) (hs : Supported ν) (Δ : ℝ) (g : Sector) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ t : ℝ, |t| < r →
      DifferentiableOn ℂ (extension ν Δ g t) (ball 0 r) := by
  obtain ⟨ε, hε, hi⟩ := h g
  filter_upwards [disk (tube_near Δ hε)] with r hr
  intro t ht
  have hd := integral_holomorphic hs g hi isOpen_ball (hr t ht)
  unfold extension
  by_cases he : g = .singlet
  · simp only [he, ite_true] at hd ⊢
    exact (wave_holomorphic (hr t ht) (0, 0)).add hd
  · simpa only [he, ite_false, zero_add] using hd

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Crossing.Spectrum
