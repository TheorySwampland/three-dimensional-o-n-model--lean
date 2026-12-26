module

public import ONModel3D.StatisticalMechanics.Cylinder.Increment.Mode

/-! Finite cosine series are closed under multiplication and polynomial substitution. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment

open MeasureTheory Filter
open Shape (widths)
open Angular (gap step)
open Direction (layerMean)
open scoped InnerProductSpace Topology

variable {N L : ℕ+} {β ρ A : ℝ} {j k : ℕ}

open Stiffness.Spectrum

variable {m n : ℕ} {a b : ℕ →₀ ℝ}

def binary (i j : ℕ) : ℕ →₀ ℝ :=
  Finsupp.single (i+j) (1/2) + Finsupp.single (i-j+(j-i)) (1/2)

theorem wave_binary (i j : ℕ) (t : ℝ) :
    wave (binary i j) t = Real.cos (i*t) * Real.cos (j*t) := by
  have he : Real.cos (((i-j+(j-i) : ℕ) : ℝ)*t) = Real.cos (i*t-j*t) := by
    rcases le_total i j with hij|hij
    · rw [Nat.sub_eq_zero_of_le hij,zero_add,Nat.cast_sub hij, sub_mul,
        ← neg_sub (i*t) (j*t), Real.cos_neg]
    · rw [Nat.sub_eq_zero_of_le hij,add_zero,Nat.cast_sub hij,sub_mul]
  rw [wave_eq,binary,map_add,form_single,form_single,cos_product,he,Nat.cast_add,add_mul]
  ring

def seriesMul (a b : ℕ →₀ ℝ) : ℕ →₀ ℝ :=
  ∑ i ∈ a.support, ∑ j ∈ b.support, (a i * b j) • binary i j

theorem wave_seriesMul (a b : ℕ →₀ ℝ) (t : ℝ) :
    wave (seriesMul a b) t = wave a t * wave b t := by
  rw [wave_eq,seriesMul,map_sum,wave_eq a, wave_eq b,form_eq _ a,form_eq _ b,Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul,smul_eq_mul,← wave_eq, wave_binary]
  ring

theorem sin_sq_series : ∃ a, ∀ t : ℝ, wave a t = Real.sin t ^ 2 := by
  refine ⟨(4 : ℝ)⁻¹ • diff 2, fun t => ?_⟩
  rw [wave_eq,map_smul,smul_eq_mul,← wave_eq,wave_diff,Nat.cast_ofNat,jump_double]
  ring

theorem polynomial_series (p : Polynomial ℝ) (a : ℕ →₀ ℝ) :
    ∃ b, ∀ t : ℝ, wave b t = p.eval (wave a t) := by
  induction p using Polynomial.induction_on with
  | C c =>
    refine ⟨Finsupp.single 0 c, fun t => ?_⟩
    rw [wave_eq,form_single]
    simp
  | add p q hp hq =>
    obtain ⟨b,hb⟩ := hp
    obtain ⟨c,hc⟩ := hq
    refine ⟨b+c, fun t => ?_⟩
    rw [wave_eq,map_add,← wave_eq,← wave_eq,hb,hc, Polynomial.eval_add]
  | monomial n c h =>
    obtain ⟨b,hb⟩ := h
    refine ⟨seriesMul b a, fun t => ?_⟩
    rw [wave_seriesMul,hb,pow_succ, ← mul_assoc]
    simp only [Polynomial.eval_mul,Polynomial.eval_X]

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Increment
end
