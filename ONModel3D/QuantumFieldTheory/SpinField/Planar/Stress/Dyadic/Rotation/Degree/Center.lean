module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Degree.Slope
public import Mathlib.Data.Finset.Max

/-! # Centering the envelope along both axes -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree

structure Prepared (g : ℕ → ℝ → ℝ) (N : ℝ) : Prop where
  slope : Supports g N
  order : InOrder g N
  first : ∀ t ∈ Set.Icc (0:ℝ) (N^16), g 0 t ≤ 0
  axis : ∀ k : ℕ, (k:ℝ) ≤ N → g k 0 ≤ 0
  top : ∀ k : ℕ, (k:ℝ) ≤ N → ∀ t ∈ Set.Icc (N^8) (N^16), g k t ≤ 7/2 * (k:ℝ) * t

/-- The common subtraction makes both axis values nonpositive. Ratios
then increase in both coordinates without an additive loss. -/
def center (G : ℕ → ℝ → ℝ) (N C : ℝ) (k : ℕ) (t : ℝ) :=
  G k t + C * N^2 * (k:ℝ)^2 - C * N^2 * (N^2+1)

variable {G : ℕ → ℝ → ℝ} {N C : ℝ}

theorem center_supports (hd : DiscreteSlope G N) (C : ℝ) : Supports (center G N C) N := by
  intro k hk t ht
  obtain ⟨A,d,ha,h⟩ := hd k hk
  obtain ⟨m,hm,he⟩ := Finset.exists_mem_eq_sup' ha (fun r : ℤ => 4*(r:ℝ)*t+d r)
  refine ⟨m, fun u hu => ?_⟩
  have hl := Finset.le_sup' (fun r : ℤ => 4*(r:ℝ)*u+d r) hm
  unfold center
  rw [h t ht, he, h u hu]
  linarith only [hl]

theorem center_order (hd : DoubleConvex G N C) (hc : 0 ≤ C) : InOrder (center G N C) N := by
  intro k hk t ht
  have he := hd.middle (k+1) (by omega) (by push_cast; linarith only [hk]) t ht
  rw [Nat.add_sub_cancel, show k+1+1=k+2 from rfl] at he
  unfold center
  push_cast
  linarith only [he, mul_nonneg hc (sq_nonneg N)]

theorem linear_bound (hd : DoubleConvex G N C) (k : ℕ) (hk : (k:ℝ) ≤ N)
    (t : ℝ) (ht : t ∈ Set.Icc (0:ℝ) (N^16)) :
    G k t ≤ (k:ℝ) * (3*t + C*N^2) := by
  induction k with
  | zero => simp [hd.zero t ht]
  | succ k ih =>
    have he := hd.step (k+1) (by omega) hk t ht
    rw [Nat.add_sub_cancel] at he
    rw [Nat.cast_succ] at hk ⊢
    linarith only [ih (by linarith only [hk]), he]

theorem prepared (hd : DiscreteSlope G N) (hg : DoubleConvex G N C)
    (hc : 0 ≤ C) (hN : C*N^2*(N^2+1) ≤ N^8/2) :
    Prepared (center G N C) N := by
  have hcn := mul_nonneg hc (sq_nonneg N)
  have hsq (k : ℕ) (hk : (k:ℝ) ≤ N) : C*N^2*(k:ℝ)^2 ≤ C*N^2*N^2 :=
    mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hk 2) hcn
  refine ⟨center_supports hd C, center_order hg hc, ?_, ?_, ?_⟩
  · intro t ht
    rw [center, hg.zero t ht, Nat.cast_zero]
    linarith only [mul_nonneg hcn (by positivity : 0 ≤ N^2+1)]
  · intro k hk
    unfold center
    linarith only [hg.initial k hk, hsq k hk]
  · intro k hk t ht
    have he : 3*t+C*N^2 ≤ 7/2*t := by
      linarith only [ht.1,hN,mul_nonneg hcn (sq_nonneg N)]
    have hb := linear_bound hg k hk t ⟨(by positivity : 0 ≤ N^8).trans ht.1, ht.2⟩
    unfold center
    linarith only [hb, hsq k hk, hcn, mul_le_mul_of_nonneg_left he (Nat.cast_nonneg k)]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Degree
end
