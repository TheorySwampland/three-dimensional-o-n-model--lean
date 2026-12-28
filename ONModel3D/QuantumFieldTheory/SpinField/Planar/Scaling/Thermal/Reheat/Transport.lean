module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Arm
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Sweep
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Potential.Average

/-! Integrate the fixed-angle inequality on each heated row before
shrinking the angle. An enlarged time interval absorbs the compact
support of one label. The row threshold can depend on both the
aperture and the interval. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Set (Icc)
open Equator.Window (Secant arm)
open Equator.Potential (shifted integral_le_shifted continuous_shifted integrated_sharp)
open Real (pi_pos)

variable {P : FieldLaw 2} {G : ℝ → ℝ} {f : ℕ → FieldLaw 2 → ℝ}
  {F : ℕ → ℝ × ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {z c C R : ℝ}
  {t e : ℕ → ℝ} {Ω : Type*} [MeasurableSpace Ω]
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x : Ω → ℝ}

/-- Control from one shifted continuum label, at summable cost over
the apertures. The limiting potential itself does not enter. -/
theorem Observation.angular_of_transport (h : Observation P G f)
    (hx : Measurable x) (hR : ∀ᵐ w ∂ρ, |x w| ≤ R)
    (hf : ∀ᶠ i in atTop, Secant (F i) (g i) z c C)
    (hc : 0 < c) (he : Summable e) (hb : FixedAperture (reading F z t))
    (hl : ∀ᶠ k in atTop, ∀ a b : ℝ, ∀ᶠ i in atTop, ∀ s ∈ Icc a b,
      shifted ρ x (fun u => clip (f k (flow P G u))) s ≤ g i (arm k) (t i + s) + e k) :
    Angular P G (deficit f) := by
  have hg : ∀ᶠ k in atTop, ∀ a b : ℝ, ∀ᶠ i in atTop, ∀ s ∈ Icc a b,
      -e k ≤ g i (arm k) (t i + s) := by
    filter_upwards [hl] with k hk a b
    filter_upwards [hk a b] with i hi s hs
    have h₀ : 0 ≤ shifted ρ x (fun u => clip (f k (flow P G u))) s :=
      integral_nonneg fun _ => (clip_bounds _).1
    linarith only [h₀, hi s hs]
  obtain ⟨B, hB⟩ := sweep hf hc he hb hg
  obtain ⟨w, hw⟩ := hR.exists
  have hR₀ := (abs_nonneg _).trans hw
  refine h.angular (B := (B + B) / (Real.pi / 2)) fun a b hab => ?_
  have hab' : a - R ≤ b + R :=
    (sub_le_self _ hR₀).trans (hab.trans (le_add_of_nonneg_right hR₀))
  have hlim : Tendsto (fun k => B + B + (b + R - (a - R)) * loss C e k) atTop (𝓝 (B + B)) := by
    simpa only [mul_zero, add_zero] using
      (((summable_loss C he).tendsto_atTop_zero.const_mul (b + R - (a - R))).const_add (B+B))
  rw [le_div_iff₀' (half_pos pi_pos)]
  refine le_of_tendsto_of_tendsto ((h.integral_clip a b).const_mul _) hlim ?_
  filter_upwards [hl, hB] with k hk hk'
  obtain ⟨i, hi, hv, ha, hb'⟩ := (hf.and ((hk (a-R) (b+R)).and
    ((hk' (a-R)).and (hk' (b+R))))).exists
  have ht : Continuous (fun u => clip (f k (flow P G u))) := continuous_clip.comp (h.time k)
  have hu := integral_le_shifted hx hR ht (fun _ => (clip_bounds _).1) hab
  have hv' := integrated_sharp hi hab' (le_refl k) (continuous_shifted hx hR ht) hv
  refine (mul_le_mul_of_nonneg_left hu (half_pos pi_pos).le).trans (hv'.trans ?_)
  refine add_le_add ?_ le_rfl
  exact sub_le_iff_le_add.mpr (by
    change reading F z t i k (b + R) ≤ B + B + reading F z t i k (a - R)
    linarith only [(abs_le.mp hb').2, (abs_le.mp ha).1])

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
