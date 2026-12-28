module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Tilt

/-! The open transfer product is the lattice integral, with the same
inverse temperature in the two end fields and all internal bonds. This
identifies the numerator and denominator in the gradient comparison. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist

open StatisticalMechanics NonGaussian MeasureTheory
open FixedCenter.Large.Charge (halfWeight dot)
open FixedCenter.Large.Cylinder (across)
open LeeYang (projection prior)
open Susceptibility.Ray (axes)
open scoped ComplexConjugate

namespace Column

def energy (Ω : Finset Site) (t : ℤ) (n : ℕ) (i : Fin (2 : ℕ+)) (η : Pattern 2 Ω) : ℝ :=
  action Ω (face Ω t) η + projection (face Ω (t + n)) i η

variable {B Ω : Finset Site} {t : ℤ} {n : ℕ}
  (hb : ∀ x ∈ B, x 0 = 0) (hΩ : Ω = Prism.column 0 B t n)

theorem source_weight (a : ℕ → ℝ) (η : Pattern 2 Ω) (i : Fin (2 : ℕ+)) :
    let s := rows hb hΩ η
    Complex.exp (perturb Ω t a η) * (Real.exp (energy Ω t n i η) : ℂ) =
      source B 0 (s 0) * path B a n 0 s * source B i (s (Fin.last n)) := by
  intro s
  have h₀ := projection_row hb hΩ η 0 0
  have hn := projection_row hb hΩ η (Fin.last n) i
  simp only [Fin.val_zero, Nat.cast_zero, add_zero] at h₀
  simp only [Fin.val_last] at hn
  rw [energy, Real.exp_add, weight_action, h₀, hn, Complex.ofReal_mul, Complex.ofReal_mul,
    ← mul_assoc, ← mul_assoc, perturbed_weight hb hΩ, source_eq, source_eq]
  unfold s
  ac_rfl

section Slice
include hb hΩ

theorem integral_source (a : ℕ → ℝ) (i : Fin (2 : ℕ+)) :
    (∫ η, Complex.exp (perturb Ω t a η) * (Real.exp (energy Ω t n i η) : ℂ) ∂prior ↥Ω 2) =
      dot (prior ↥B 2) (wall B) (travel B a n 0 (source B i)) := by
  refine Eq.trans ?_ ((integral_rows hb hΩ (fun s =>
    source B 0 (s 0) * path B a n 0 s * source B i (s (Fin.last n)))).trans ?_)
  · exact integral_congr_ae (.of_forall fun η => source_weight hb hΩ a η i)
  · rw [path_integral, dot]
    simp only [Complex.conj_eq_iff_im.mpr (wall_real B _).1]
    rfl

theorem unshifted (i : Fin (2 : ℕ+)) :
    (LeeYang.partition (energy Ω t n i) : ℂ) =
      dot (prior ↥B 2) (wall B) ((step B 0 ^ n) (source B i)) := by
  have h := integral_source hb hΩ 0 i
  have hz (η : Pattern 2 Ω) : perturb Ω t 0 η = 0 := by
    simp [perturb, FixedCenter.Large.twist, turn]
  have he : travel B 0 n 0 = step B 0 ^ n := travel_const B fun _ _ _ => rfl
  simp only [hz, Complex.exp_zero, one_mul, integral_complex_ofReal, he] at h
  exact h

theorem unshifted_zero :
    LeeYang.partition (energy Ω t n 0) = aligned B n := by
  exact (Complex.ofReal_re _).symm.trans (congrArg Complex.re (unshifted hb hΩ 0))

theorem shifted_integral (μ : ℝ) (k m : ℕ) (hn : n = 2 * k + m) :
    (∫ η, Complex.exp (perturb Ω t (across μ k (k + m)) η) *
        (Real.exp (energy Ω t n 0 η) : ℂ) ∂prior ↥Ω 2).re =
      shifted B k m μ := by
  rw [integral_source hb hΩ, travel_central B μ k m n hn, mul_apply_eq_comp, mul_apply_eq_comp,
    (step_positive B 0).pow_symm]
  rfl

end Slice

theorem energy_standard (R : ℕ) :
    energy (standardCylinder R) (-(R : ℤ)) (2 * R) 0 = action (standardCylinder R) (ends R) := by
  funext η
  have ht : -(R : ℤ) + ((2 * R : ℕ) : ℤ) = R := by omega
  rw [energy, ht, ends, action, action, Stiffness.Slab.act, Stiffness.Slab.act]
  simp only [projection, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  ring

end Column

theorem joint_eq (R n : ℕ) (i : Fin (2 : ℕ+)) :
    (Patch.joint R n i : ℂ) =
      dot (prior ↥(base R) 2) (wall (base R))
        ((step (base R) 0 ^ n) (Column.source (base R) i)) := by
  have h := Column.unshifted (Prism.face_flat 0 (4 * R)) (Ω := Patch.slab R n)
    (t := 0) (n := n) rfl i
  unfold Column.energy at h
  simp only [zero_add] at h
  exact h

theorem joint_aligned (R n : ℕ) : Patch.joint R n 0 = aligned (base R) n :=
  (Complex.ofReal_re _).symm.trans (congrArg Complex.re (joint_eq R n 0))

/-- The finite angular ratio is precisely the central transfer matrix
element divided by the full aligned matrix element. -/
theorem ratio_mul_aligned (R : ℕ) (μ : ℝ) :
    ratio R μ * aligned (base R) (2 * R) = shifted (base R) (R / 2) (span R) μ := by
  let G := graph (standardCylinder R)
  have he := Susceptibility.Ray.spun_eq G.left G.right G.nonneg (w := ends R)
    (fun x => add_nonneg (face_nonneg _ x) (face_nonneg _ x))
    (fun e => phase R μ (G.right e) - phase R μ (G.left e))
  have h₀ := Column.unshifted_zero (Prism.face_flat 0 (4 * R)) (Column.standard_column R)
  have h₁ := Column.shifted_integral (Prism.face_flat 0 (4 * R)) (Column.standard_column R)
    μ (R / 2) (span R) (split_span R).symm
  rw [Column.energy_standard] at h₀ h₁
  rw [← h₁, ← h₀, mul_comm]
  dsimp only [G] at he
  rw [Column.gradient_eq] at he
  dsimp only [ratio]
  rw [Column.gradient_eq]
  exact he.symm

theorem standard_estimate {R : ℕ} (hR : 1 ≤ R) (μ : ℝ) :
    (R * μ) ^ 2 * standardCurvature R / 2 ≤
      endCost R + 162 * (R : ℝ) ^ 3 * pressure μ :=
  standard_le_pressure hR (ratio_mul_aligned R μ) (sectionGain_le R μ)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist
end
