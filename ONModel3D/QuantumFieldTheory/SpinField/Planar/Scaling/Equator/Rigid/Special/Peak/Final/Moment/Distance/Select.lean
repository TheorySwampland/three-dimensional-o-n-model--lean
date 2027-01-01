module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Moment.Distance.Assemble
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one threshold for all source amplitudes without changing the exponents. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment

open Real Set Critical NonGaussian MeasureTheory Stress.Fixed
open Equator.Quiet.Profile.Insertion (Frame PositiveSource dyadicCost)
open Equator.Quiet.Profile.Insertion.Frame (Shell)
open Equator.Quiet.Profile (Primitive)
open QFTInfra.Foundation (Point)
open Source.Lattice (Window)
open Source.Insertion (coefficient)
open Asymmetric (Decay vacuum)

namespace Distance

variable {F : Frame} {g : Primitive.Control} {B d r u v w b M C a q l σ K H G x : ℝ}
    {z : Site} {f k ω : Point 2 → ℝ}
    {S : Shell F.ν B g} {W : Window} {c : Point 2}
    {A D R X L t p ε δ β : ℝ} {J : Site → ℝ} {i : Fin 3}


variable {ν : Construction.Mesh.Grid.Law} {e m ξ α U η T j K₀ C₀ C₁ K₁ : ℝ}
open Filter


variable {P Q I E k₀ k₁ k₂ : ℝ}

/-- The scales t and X are respectively the trigger and the final cost. -/
structure Selected (Y : Shell ν B g) (K₀ C₀ P Q I k₀ k₁ k₂ E T X : ℝ) : Prop where
  threshold : 10^4*Y.W ≤ T
  cut : k₀ ≤ T
  broad : 1 ≤ C₀
  active : 1 ≤ K₀
  exponent : 1 ≤ P
  order : P ≤ E ∧ Q ≤ E ∧ I ≤ E ∧ C₀ ≤ E
  more : 2*T ≤ X ∧ k₁ ≤ X ∧ k₂ ≤ X ∧ 10^4*K₀ ≤ X ∧ 10^4*8^3 ≤ X

namespace Selected

variable {Y : Shell ν B g} (h : Selected Y K₀ C₀ P Q I k₀ k₁ k₂ E T X)
include h

theorem time : 1 ≤ T := by linarith only [h.threshold,Y.wide.2]
theorem large : 1 ≤ X := by linarith only [h.time,h.more.1]
theorem degree : 1 ≤ E := h.exponent.trans h.order.1

theorem fee (hA : 1 ≤ A) :
    10^4*Y.W ≤ T*A^P ∧ 10^4*(K₀*A^C₀) ≤ X*A^E ∧ 10^4*(8^3*A) ≤ X*A^E := by
  have hv := zero_le_one.trans h.large
  have ht := zero_le_one.trans h.time
  have hi := one_le_rpow hA (zero_le_one.trans h.exponent)
  refine ⟨h.threshold.trans (le_mul_of_one_le_right ht hi),?_,?_⟩
  · rw [← mul_assoc]
    exact lift hA h.order.2.2.2 h.more.2.2.2.1 hv
  rw [← mul_assoc]
  simpa only [rpow_one] using lift hA h.degree h.more.2.2.2.2 hv

theorem size (hA : 1 ≤ A) :
    1 ≤ T*A^P ∧ 2*(T*A^P) ≤ X*A^E ∧ T*A^P ≤ X*A^E := by
  have h₁ := one_le_mul_of_one_le_of_one_le h.time
    (one_le_rpow hA (zero_le_one.trans h.exponent))
  have h₂ := lift hA h.order.1 h.more.1 (zero_le_one.trans h.large)
  rw [mul_assoc] at h₂
  exact ⟨h₁,h₂,by linarith only [h₁,h₂]⟩

theorem pack (hA : 1 ≤ A) (ha : 0 < a) (hd : δ ∈ Ioc (0:ℝ) (1/2))
    (v : One F W a B σ δ k₁ Q) (u : Direct F W a B σ δ k₀ P)
    (j : Joined F W a B σ ε k₂ I (2*T) P) :
    Costs F W a B σ δ ε A (T*A^P) (X*A^E) := by
  have h₀ := zero_le_one.trans h.large
  obtain ⟨ht,hx,hh⟩ := h.size hA
  exact assemble v u j ha hd hA rfl ht hx
    (lift hA h.order.2.1 h.more.2.1 h₀)
    (lift hA h.order.2.2.1 h.more.2.2.1 h₀)
    (mul_le_mul_of_nonneg_right h.cut (by positivity)) hh

end Selected
end Distance

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final.Moment
