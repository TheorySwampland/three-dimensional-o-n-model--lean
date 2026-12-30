module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark.Leading

/-! Multiply the radial step by the observation radius. The two output equations then have the exact coefficients of the forward renewal. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark

open Letter.Period.Magnetic.Germ (WeakBound)

namespace Chain

variable {κ J X : Type} [CommRing J] [AddCommGroup X] [Module J X]

variable [Algebra ℝ J] {γ : ℝ} {h : J} (a : Chain κ J X)
    (O : X →ₗ[J] J) (x z : X)

def detector (i : κ) : X →ₗ[J] J :=
  (LinearMap.proj i).comp (a.D.comp a.G)

theorem weighted_read (γ : ℝ) (n : ℕ) :
    (a.weighted (algebraMap ℝ J γ)).read O x n = γ^n • a.read O x n := by
  rw [read,weighted_power,map_smul,smul_eq_mul,Algebra.smul_def,map_pow]
  rfl

theorem weighted_signal (γ : ℝ) (n : ℕ) (i : κ) :
    (a.weighted (algebraMap ℝ J γ)).signal x (n+1) i =
      γ^(n+1) • a.read (a.detector i) x (n+1) :=
  a.weighted_read (a.detector i) x γ (n+1)

theorem scalar (ha : Asymptotic a.T γ h x z O) :
    WeakBound fun n => (a.weighted (algebraMap ℝ J γ)).read O x n -
      (algebraMap ℝ J γ * h)^n * O z := by
  have he (n : ℕ) : (a.weighted (algebraMap ℝ J γ)).read O x n -
      (algebraMap ℝ J γ * h)^n * O z =
      γ^n • (O ((a.T^n) x) - h^n * O z) := by
    rw [weighted_read,mul_pow,mul_assoc,smul_sub,Algebra.smul_def,Algebra.smul_def,
      Algebra.smul_def,map_pow]
    rfl
  simp only [he]
  exact ha

theorem vector (i : κ) (ha : Asymptotic a.T γ h x z (a.detector i)) :
    WeakBound fun n => (a.weighted (algebraMap ℝ J γ)).signal x n i -
      (algebraMap ℝ J γ * h)^n * a.D (a.G z) i := by
  intro μ
  obtain ⟨C,hC⟩ := a.scalar (a.detector i) x z ha μ
  refine ⟨max |μ ((a.weighted (algebraMap ℝ J γ)).signal x 0 i -
    (algebraMap ℝ J γ * h)^0 * a.D (a.G z) i)| C,?_⟩
  rintro (_|n)
  · exact le_max_left _ _
  exact (hC (n+1)).trans (le_max_right _ _)

end Chain

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Mark
end
