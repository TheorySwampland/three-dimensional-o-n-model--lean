module

public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Concentration
public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Rank
public import ONModel3D.StatisticalMechanics.Cylinder.Smoothing.Stability

/-! One nonnegative normalized polynomial kernel gives a finite-rank
stabilizer average with uniform control of all stabilizer derivatives
of order two. The bounds are independent of the internal type. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing

open Restriction Character MeasureTheory

theorem bounded (N : ℕ+) (n : ℕ) :
    ∃ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ (d : ℕ+) (R : Action N d) (hR : IsType R),
      Module.finrank ℂ (LinearMap.range (average (kernel N n) R)) ≤ M ∧
      ∀ v ∈ LinearMap.range (average (kernel N n) R), Rotor.Stable hR C v :=
  ⟨Module.finrank ℂ (space N n), constant N n, constant_nonneg N n, fun _ _ hR =>
    ⟨rank_bound n hR, fun _ hv => stable hR hv⟩⟩

theorem exists_kernel {N : ℕ+} {U : Set (H N)} (hU : IsOpen U) (h1 : 1 ∈ U)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ n : ℕ, ∃ M : ℕ, ∃ C : ℝ, 0 ≤ C ∧
      Continuous (kernel N n) ∧ (∀ h, 0 ≤ kernel N n h) ∧
      (∫ h, kernel N n h ∂haar (H N)) = 1 ∧
      (∫ h in Uᶜ, kernel N n h ∂haar (H N)) ≤ δ ∧
      (∀ h, kernel N n h⁻¹ = kernel N n h) ∧
      ∀ (d : ℕ+) (R : Action N d) (hR : IsType R),
        Module.finrank ℂ (LinearMap.range (average (kernel N n) R)) ≤ M ∧
        ∀ v ∈ LinearMap.range (average (kernel N n) R), Rotor.Stable hR C v := by
  obtain ⟨n,hn⟩ := (concentrate hU h1 hδ).exists
  obtain ⟨M,C,hC,h⟩ := bounded N n
  exact ⟨n,M,C,hC,continuous_kernel N n,kernel_nonneg n,kernel_mass N n,hn,kernel_inv n,h⟩

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Smoothing
end
