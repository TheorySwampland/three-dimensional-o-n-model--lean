module

public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Charge
public import ONModel3D.StatisticalMechanics.Susceptibility.Average.Charge

/-! Bounds for the deficit and for higher charges in an arbitrary frame. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe

open LeeYang

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E] [DecidableEq V]
  {D : ℝ} (A : Frame N V E D) {f : V → ℝ}

theorem charge_nonneg (hf : ∀ x, 0 ≤ f x) (l : List V) :
    0 ≤ mean (A.action f) (charge A.i A.j l) :=
  Average.charge_nonneg A.ij A.ferro hf (fun x => ⟨A.free_i x, A.free_j x⟩) l

theorem defect_le_mul (hf : ∀ x, 0 ≤ f x) (x y : V) :
    A.defect f x y ≤ A.m f x * A.m f y :=
  defect_le A (charge_nonneg A hf) x y

theorem frame_charge_le (hf : ∀ x, 0 ≤ f x) (x : V) (k : ℕ) :
    mean (A.action f) (fun σ => ((((σ x).val A.i : ℂ) + Complex.I * (σ x).val A.j)^k).re) ≤
      (A.m f x)^k :=
  charge_pow_le A.ij (admits A f) (charge_nonneg A hf) x k

theorem defect_zero (x y : V) : A.defect 0 x y = 0 := by
  have h := defect_le_mul A (f := 0) (fun _ => le_rfl) x y
  simp only [ward, Pi.zero_apply, zero_mul, Finset.sum_const_zero] at h
  exact le_antisymm h (defect_nonneg A _ x y)

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Probe
end
