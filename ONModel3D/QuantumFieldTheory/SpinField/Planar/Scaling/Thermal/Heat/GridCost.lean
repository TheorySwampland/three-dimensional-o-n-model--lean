module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.GridColumn

/-! The unmixed bounds for the two signed configurations imply the
integrable lattice cost. The power is doubled exactly once. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature

open Critical Collision Filter MeasureTheory Set
open QFTInfra.Foundation (Point)
open Diagonal (Positions cost)

variable {ν : State} {t : ℝ} {u : ℕ → ℕ} {m : ℕ} {K : Fin m → Set (Point 2)}
    {d : Marking ν t u} {j : Fin 3} {T : ℕ → Grid K}
    {l : Fin m → Bool} {b : ℕ → ℝ} {w : Fin m → Point 2 → ℝ}

/-- The one-copy control can be checked above each microscopic
cell scale. Unlike the final coefficient bound, it may depend on
the chosen windows and on the fixed outer radius. -/
def Dominated (d : Marking ν t u) (j : Fin 3) (T : ℕ → Grid K)
    (l : Fin m → Bool) (b : ℕ → ℝ) (w : Fin m → Point 2 → ℝ) : Prop :=
  ∃ Δ R : ℝ, 0 < Δ ∧ Δ < 3/4 ∧ 0 ≤ R ∧
    ∀ᶠ n in atTop, ∀ᵐ z ∂Diagonal.domain (double K),
      ∃ A B : ℝ, 4 * |weight w z| * A * B ≤ R ∧
        (differenceLayer d j T l b n z).Local (A * cost (2*Δ) z) ∧
        (sumLayer d j T l b n z).Local (A * cost (2*Δ) z) ∧
        (differenceLayer d j T l b n z).Response (B * cost (2*Δ) z) ∧
        (sumLayer d j T l b n z).Response (B * cost (2*Δ) z)

theorem Dominated.lattice (hd : Dominated d j T l b w) :
    ∃ Δ R : ℝ, 0 < Δ ∧ Δ < 3/4 ∧ 0 ≤ R ∧
      ∀ᶠ n in atTop, ∀ᵐ z ∂Diagonal.domain (double K),
        |replica d j T l (normalized b w) n z| ≤ R * cost (4*Δ) z := by
  obtain ⟨Δ,R,hΔ,hΔ',hR,hr⟩ := hd
  refine ⟨Δ,R,hΔ,hΔ',hR,?_⟩
  filter_upwards [hr] with n hn
  filter_upwards [hn] with z hz
  obtain ⟨A,B,hAB,hx,hy,hX,hY⟩ := hz
  rw [replica_eq,← Diagonal.cost_sq]
  refine (Layer.mixed_bound (a := weight w z) hx hy hX hY).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hAB (sq_nonneg (cost (2*Δ) z)))
  exact le_of_eq (by ring)

/-- The unintegrated bounds on the two angular placements. Only
magnetic replacements are needed above the separation cutoff. -/
def Estimates (K : Fin m → Set (Point 2)) (w : Fin m → Point 2 → ℝ)
    (X Y : Positions (Fin m) → Layer) (S B v : ℝ) : Prop :=
  ∃ Δ q M D C : ℝ, 0 < Δ ∧ 4*Δ < q ∧ q < 3 ∧ M+11 ≤ D*(q-4*Δ) ∧
    0 ≤ C ∧ C * (∫ z, Diagonal.envelope q z ∂Diagonal.domain (double K)) ≤ B ∧
    (∀ᵐ z ∂Diagonal.domain (double K), (∀ i, S^(-D) < Diagonal.gap z i) →
      ∃ P Q : ℝ, 0 ≤ Q ∧ 4 * |weight w z| * P * Q ≤ C ∧
      (X z).Local (P * cost (2*Δ) z) ∧ (Y z).Local (P * cost (2*Δ) z) ∧
      Nonempty ((X z).Replacement (Q * cost (2*Δ) z) v (S ^ (-(11:ℝ)))) ∧
      Nonempty ((Y z).Replacement (Q * cost (2*Δ) z) v (S ^ (-(11:ℝ))))) ∧
    (∀ᵐ z ∂Diagonal.domain (double K), (∃ i, Diagonal.gap z i ≤ S^(-D)) →
      ∃ P Q : ℝ, 4 * |weight w z| * P * Q ≤ C ∧
      (X z).Local (P * cost (2*Δ) z) ∧ (Y z).Local (P * cost (2*Δ) z) ∧
      (X z).Response (Q * cost (2*Δ) z * S^M) ∧
      (Y z).Response (Q * cost (2*Δ) z * S^M))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Quadrature
