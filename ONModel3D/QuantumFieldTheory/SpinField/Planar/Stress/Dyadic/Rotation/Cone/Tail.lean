module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Tail.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Cone.Tail.Segment

/-!
# A positive Fourier tail on a complex segment

The two-sided boundary series need only match the holomorphic function
near zero. Eventual positivity on one side forces exponential summability
on that side through the whole closed segment.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail

open Complex MeasureTheory Filter Metric Set
open scoped Topology ComplexOrder ENNReal

variable {a : ℤ → ℂ} {b : ℝ} {U : Set ℂ} {f : ℂ → ℂ}

/-- Any fixed initial shift is allowed. -/
theorem summable_exp_shift (ha : Summable a) {j : ℤ} (hp : ∀ n : ℕ, 0 ≤ a (n+j))
    (hb : 0 < b) (hu : IsOpen U) (hs : ∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ U)
    (hf : DifferentiableOn ℂ f U)
    (he : ∀ᶠ q : ℝ in 𝓝 0, f q = ∑' n : ℤ, a n * exp (-(n:ℂ) * q * I))
    {s : ℝ} (h₀ : 0 < s) (h₁ : s ≤ b) :
    Summable (fun n : ℕ => a (n+j) * exp ((n:ℂ) * s)) := by
  obtain ⟨_,_,ho,hi,hd,hg⟩ := extend_ahead ha j hb hu hs hf he
  exact (segment (summable_ahead ha j) hp ho hi hd hg h₀ h₁).1

/-- Exponential bound for the nonnegative axial Fourier tail. -/
theorem summable_exp (ha : Summable a) (hp : ∀ n : ℕ, 0 ≤ a ((n:ℤ)+4))
    (hb : 0 < b) (hu : IsOpen U) (hs : ∀ t ∈ Icc 0 b, (t:ℂ) * I ∈ U)
    (hf : DifferentiableOn ℂ f U)
    (he : ∀ᶠ q : ℝ in 𝓝 0, f q = ∑' n : ℤ, a n * exp (-(n:ℂ) * q * I)) :
    ∀ s ∈ Ioo 0 b, Summable (fun n : ℕ => a ((n:ℤ)+4) * exp ((n:ℂ) * s)) :=
  fun _ h => summable_exp_shift ha hp hb hu hs hf he h.1 h.2.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Cone.Tail
end
