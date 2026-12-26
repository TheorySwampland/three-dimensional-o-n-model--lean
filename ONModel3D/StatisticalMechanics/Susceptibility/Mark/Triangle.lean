module

public import ONModel3D.StatisticalMechanics.Susceptibility.Mark.Reduction

/-! The three nonnegative tables in anisotropy/null (2). Each of the three
quadratic factors has three nonnegative terms. Keeping the six orders of
the three different pairs gives the prescribed triangle. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark

open MvPolynomial
open FixedCenter.Large.Projection
open FixedCenter.Large.Radial (Positive positive_C)

variable {N : ℕ+} {V E : Type} [Fintype V] [Fintype E]
  {P Q R : V → ℝ}

def weightedPair (r : ℝ) (P Q : V → ℝ) : Reading V N := fun c => C r * couple P Q c

theorem positive_weighted {r : ℝ} (hr : 0 ≤ r) (hp : 0 ≤ P) (hq : 0 ≤ Q) (c : Fin N) :
    Positive (weightedPair r P Q c) :=
  (positive_C hr).mul ((positive_leg _ hp).mul (positive_leg _ hq))

theorem contraction_null (P Q R : V → ℝ) :
    contraction (N := N) (P + Q + R) (P - Q) R =
      weightedPair 4 P Q + weightedPair 2 P R + weightedPair 2 Q R := by
  funext c
  simp only [contraction, Pi.sub_apply, Pi.add_apply, square, weightedPair, couple,
    leg_add, leg_sub, map_ofNat]
  ring

namespace Triple

variable (G : Triple N V E)

/-- The kernel applied to two tables. -/
def kernel (P Q : V → ℝ) := G.avg (leg G.j P * leg G.j Q)

theorem kernel_nonneg (hp : 0 ≤ P) (hq : 0 ≤ Q) : 0 ≤ G.kernel P Q :=
  expect_nonneg G.ferro G.nonneg ((positive_leg _ hp).mul (positive_leg _ hq))

/-- Three fixed pairs, all in different transverse coordinates. -/
def triangle (P Q R : V → ℝ) :=
  G.form (couple P Q) (couple P R) (couple Q R)

theorem triangle_weighted (P Q R : V → ℝ) :
    G.form (weightedPair 4 P Q) (weightedPair 2 P R) (weightedPair 2 Q R) =
      16 * G.triangle P Q R := by
  rw [triangle, form, form, ← G.avg_C]
  congr 1
  simp only [weightedPair, map_ofNat]
  ring

theorem triangle_le (hp : 0 ≤ P) (hq : 0 ≤ Q) (hr : 0 ≤ R) :
    96 * G.triangle P Q R ≤ (4 * G.kernel P Q + 2 * G.kernel P R + 2 * G.kernel Q R) ^ 3 := by
  have h := G.contraction_le (causal_null G.jk G.jl G.kl hp hq hr)
  rw [contraction_null] at h
  have h1 := G.cubic_lower ((couple_equivariant P Q).scale 4) ((couple_equivariant P R).scale 2)
    ((couple_equivariant Q R).scale 2) (positive_weighted (by norm_num) hp hq)
    (positive_weighted (by norm_num) hp hr) (positive_weighted (by norm_num) hq hr)
  have h2 := h1.trans h
  change 6 * G.form (weightedPair 4 P Q) (weightedPair 2 P R) (weightedPair 2 Q R) ≤ _ at h2
  rw [G.triangle_weighted, ← mul_assoc, show (6:ℝ) * 16 = 96 by norm_num] at h2
  simpa only [Pi.add_apply, map_add, weightedPair, avg_C, couple, kernel] using h2

theorem kernel_scale (P Q : V → ℝ) (r s : ℝ) :
    G.kernel (r • P) (s • Q) = r * s * G.kernel P Q := by
  rw [kernel, kernel, ← G.avg_C, leg_smul, leg_smul, map_mul C r s]
  exact congrArg _ (by ring)

theorem triangle_scale (P Q R : V → ℝ) (r s t : ℝ) :
    G.triangle (r • P) (s • Q) (t • R) = (r*s*t)^2 * G.triangle P Q R := by
  rw [triangle, triangle, form, form, ← G.avg_C]
  congr 1
  simp only [couple, leg_smul, map_pow, map_mul]
  ring

end Triple

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Mark
end
