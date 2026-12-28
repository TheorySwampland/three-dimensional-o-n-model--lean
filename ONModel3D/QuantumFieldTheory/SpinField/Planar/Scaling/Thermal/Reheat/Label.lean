module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Transport
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Pulse.Result

/-! Averaging the two straight-arm observations on each row. Only a
one-sided comparison to the physical limit is used. After the arm
has been fixed, the labels in both contacts stay in a common compact
time interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat

open Critical Filter MeasureTheory NonGaussian StatisticalMechanics.PhaseDiagram
open Critical.Drop (axial)
open scoped Topology

open Set (Icc)
open Equator.Window (Secant arm)
open Equator.Potential (shifted shifted_integrable)

variable {Ω : Type*} [MeasurableSpace Ω]

/-- Two contacts with a common law of the time labels. The raw
observation is the arm secant minus the rectangular rate. -/
def Average (ρ : Measure Ω) (x y : Ω → ℝ) (u : ℕ → ℕ → ℝ → ℝ)
    (g : ℕ → ℝ → ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ a b : ℝ, ∀ᶠ i in atTop, ∀ s ∈ Icc a b,
    let v := fun w => u i k (t i + s + x w) + u i k (t i + s + y w)
    Integrable v ρ ∧ g i (arm k) (t i + s) = ∫ w, v w ∂ρ

/-- The contact comparison is local in time, at one fixed arm. -/
def Identifies (P : FieldLaw 2) (G : ℝ → ℝ) (f : ℕ → FieldLaw 2 → ℝ)
    (u : ℕ → ℕ → ℝ → ℝ) (t : ℕ → ℝ) : Prop :=
  ∀ᶠ k in atTop, ∀ a b : ℝ, ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, ∀ s ∈ Icc a b,
    f k (flow P G s) ≤ u i k (t i + s) + ε

variable {P : FieldLaw 2} {G : ℝ → ℝ} {f : ℕ → FieldLaw 2 → ℝ}
  {F : ℕ → ℝ × ℝ → ℝ} {g : ℕ → ℝ → ℝ → ℝ} {z c C R : ℝ}
  {t e : ℕ → ℝ} {u : ℕ → ℕ → ℝ → ℝ}
  {ρ : Measure Ω} [IsProbabilityMeasure ρ] {x y : Ω → ℝ}

theorem Observation.angular_of_average (h : Observation P G f)
    (hx : Measurable x) (hR : ∀ᵐ w ∂ρ, |x w| ≤ R ∧ |y w| ≤ R)
    (hf : ∀ᶠ i in atTop, Secant (F i) (g i) z c C)
    (hc : 0 < c) (hb : FixedAperture (reading F z t))
    (ha : Average ρ x y u g t) (hi : Identifies P G f u t)
    (he : Summable e) (hp : ∀ k, 0 < e k)
    (hl : ∀ k s, -e k ≤ f k (flow P G s)) : Angular P G (deficit f) := by
  have h₁ := hR.mono fun _ hw => hw.1
  refine h.angular_of_transport hx h₁ hf hc (he.mul_left 4) hb ?_
  filter_upwards [ha, hi] with k hak hik a b
  filter_upwards [hak a b, hik (a-R) (b+R) _ (hp k)] with i hv hu s hs
  obtain ⟨hraw, heq⟩ := hv s hs
  have ht : Continuous (fun r => clip (f k (flow P G r))) := continuous_clip.comp (h.time k)
  have hg := shifted_integrable hx h₁ ht s
  let D := 4 * e k
  change _ ≤ g i (arm k) (t i + s) + D
  rw [heq, shifted, show D = ∫ _ : Ω, D ∂ρ by simp, ← integral_add hraw (integrable_const D)]
  apply integral_mono_ae hg (hraw.add (integrable_const D))
  filter_upwards [hR] with w hw
  have hget (r : ℝ) (hr : |r| ≤ R) :
      clip (f k (flow P G (s + r))) ≤ u i k (t i + s + r) + 2 * e k := by
    have hz := hu (s + r) ⟨by linarith only [hs.1, (abs_le.mp hr).1],
      add_le_add hs.2 (abs_le.mp hr).2⟩
    rw [← add_assoc] at hz
    refine (min_le_right _ _).trans (max_le ?_ ?_)
    · linarith only [hl k (s+r), hz]
    · linarith only [hp k, hz]
  simp only [Pi.add_apply, D]
  linarith only [hget (x w) hw.1, hget (y w) hw.2, (clip_bounds (f k (flow P G (s + y w)))).1]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat
end
