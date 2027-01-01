module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe.Whole

/-! Absorb the fixed coefficient prefactor and select a single integer rate on the entire moving interval. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe

open Finset Filter Real
open scoped Topology Classical

variable {l L : Filter ℕ} {T j : ℕ → ℕ}

open Critical Reference
open Magnetic.Word.Survey (Broad privateLaw sparseCost)
open Magnetic.Actual.Integrability (Whole)

variable {A X : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [NormedAddCommGroup X] [NormedSpace ℝ X]
    {U : ℤ → Reference.Expansion ℕ A X} {q : ℕ → ℤ → Letters A}

def Bounds (U : ℤ → Reference.Expansion ℕ A X) (k p B C s j : ℕ) : Prop :=
  ∀ x : X, ‖x‖ ≤ 1 → ∀ S ⊆ box (size B j), ∀ {I : Type} [Fintype I],
    ∀ P : (↥S → A) → I → ℝ, privateLaw P →
      sparseCost P U s (-(j:ℤ)) x k p ≤ exp (((C:ℝ)+1)*j)

omit [MeasurableSpace A] [MeasurableSingletonClass A] in
theorem monotone (U : ℤ → Reference.Expansion ℕ A X) (k p B s j : ℕ) :
    Monotone fun c => Bounds U k p B c s j := by
  intro c d hcd hc x hx S hS I _ P hp
  exact (hc x hx S hS P hp).trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right
    (add_le_add (Nat.cast_le.mpr hcd) le_rfl) (Nat.cast_nonneg _)))

theorem payment (k p : ℕ) {C : ℝ} (hC : 0 < C) :
    ∃ D : ℕ, ∀ i ≥ (1:ℕ), (k+2:ℝ)^(p+1) * exp (C*(1+i:ℝ)) ≤ exp (((D:ℝ)+1)*i) := by
  let K := (k+2:ℝ)^(p+1)
  obtain ⟨D,hD⟩ := exists_nat_gt (K+2*C)
  refine ⟨D,?_⟩
  intro i hi
  have hk : K ≤ exp K := (le_add_of_nonneg_right zero_le_one).trans (add_one_le_exp _)
  refine (mul_le_mul_of_nonneg_right hk (exp_pos _).le).trans ?_
  rw [← exp_add,exp_le_exp]
  have hu : 1 ≤ (i:ℝ) := by exact_mod_cast hi
  have hn : 0 ≤ K := by unfold K; positivity
  linarith only [mul_le_mul_of_nonneg_left hu hn,mul_le_mul_of_nonneg_left hu hC.le,
    mul_le_mul_of_nonneg_right hD.le (Nat.cast_nonneg (α := ℝ) i),hu]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Probe
end
