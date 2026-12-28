module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Column

/-! Finite-order form of the first short-distance estimate in
`heated/transfer.md`. The local shape cutoff and the cutoff of the
exterior word have a fixed polynomial cost, chosen before the desired
order. The two scalar stencils can have different lengths and roots. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated

open Heat Heat.Dyadic Filter

def Stencil (f : ℕ → ℝ) (ρ J B : ℝ) (m : ℕ) (K : ℝ) : Prop :=
  ∃ r : List ℝ, Stable r ∧ r.length ≤ m ∧ price r ≤ K ∧
    ∀ j : ℕ, |eliminate r f (j+1) - eliminate r f j| ≤ B * (ρ/2^j) ^ J

/-- There is no division by the outer expectation in either raw
column. The largest width is the first member of the dyadic path. -/
def Expansion (P : FieldLaw 2) (Δ : ℝ) : Prop :=
  ∀ N : ℕ, ∃ D : ℝ, ∀ J ≥ (1:ℝ), ∃ (m : ℕ) (K R ε : ℝ),
    1 ≤ K ∧ 0 < ε ∧ ∀ᶠ s : ℝ in atTop, ∀ x : Table N s,
      (∀ j, ‖x.x j‖ ≤ N+2) → ∀ A i k w, Fits x A i k w R → 2^k * w ≤ ε →
      Stencil (x.raw A i k Δ w (x.paired P)) (2^k*w) J (K*s^D) m K ∧
      Stencil (x.raw A i k Δ w (x.plain P)) (2^k*w) J (K*s^D) m K

variable {f : ℕ → ℝ} {ρ J B K : ℝ} {m : ℕ}

theorem Stencil.geometric (h : Stencil f ρ J B m K) (hρ : 0 < ρ) (hJ : 1 ≤ J)
    (hB : 0 ≤ B) :
    ∃ r : List ℝ, Stable r ∧ r.length ≤ m ∧ price r ≤ K ∧ Remainder r f (B * ρ ^ J) (1/2) := by
  obtain ⟨r,hr,hm,hk,he⟩ := h
  refine ⟨r,hr,hm,hk,fun j => (he j).trans ?_⟩
  rw [div_eq_mul_inv,Real.mul_rpow hρ.le (by positivity),mul_assoc,
    one_div,inv_pow]
  apply mul_le_mul_of_nonneg_left _ hB
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact Real.rpow_le_self_of_le_one (by positivity)
    (inv_le_one_of_one_le₀ (one_le_pow₀ one_le_two)) hJ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated
