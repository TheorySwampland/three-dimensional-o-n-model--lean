module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward.Floor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward.Loss

/-! First fix a full-clock lower bound, then choose the initial
radius to lose at most half of it. The resulting lower bound is
independent of the intermediate point-splitting scale. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward

open Current.Twist.Row.Aperture.Saving (Cell ball Kept)
open Thermal.Length
open Filter NonGaussian Bridge StatisticalMechanics.PhaseDiagram Scaling.Record
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open scoped ENNReal Classical

variable {N j i k q B : ℕ} {x a b : Cell N} {p A K C M ε : ℝ}
variable {V : Contact.Annulus} {d : ℝ} {u : ℕ → ℕ}

/-- The lower bound on the auxiliary dipole holds simultaneously
for every admissible pair of endpoints and every retained table. -/
structure Source (τ : Length.Band) (V : Contact.Annulus) (j k q N : ℕ) (d : ℝ) : Prop where
  full : Floor τ V j N d
  residual : ∀ x a b : Cell N, x.val ∈ Contact.region V j →
    a.val ∈ patch V j → b.val ∈ patch V j →
    2*(2:ℝ)^(j-k) ≤ dist a.val x.val → 2*(2:ℝ)^(j-k) ≤ dist b.val x.val →
    ∀ f, Kept (ball x.val (2^(j-q))) 1 f →
    d * axial (XY.freeState τ) (2^j) ≤ response (Clock.graph τ N) f a b

theorem source {γ : ℕ → ℝ} (hb : Bounds) (h : Plateau γ u M) (hM : 0 < M)
    (V : Contact.Annulus) :
    ∃ d > (0:ℝ), ∀ k : ℕ, ∀ᶠ q : ℕ in atTop, ∀ᶠ n in atTop, ∀ᶠ N in atTop,
      Source (row h n) V (u n) k q N d := by
  obtain ⟨d,hd,hw⟩ := floor hb V
  refine ⟨d,hd,fun k => ?_⟩
  filter_upwards [loss hb h hM V k hd] with q hq
  filter_upwards [hq,h.short.eventually_le_const one_pos] with n hn hm
  filter_upwards [hn,hw (row h n) (u n) hm] with N hN h₀
  refine ⟨h₀,fun x a b hx ha hb' h₁ h₂ f he => ?_⟩
  have h₃ := hN x a b hx h₁ h₂ f he
  change response _ _ _ _ ≤ d * axial (XY.freeState (row h n)) (2^(u n)) + _ at h₃
  linarith only [h₀.response a b ha hb',h₃]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Infrared.Aperture.Mark.Saving.Forward
end
