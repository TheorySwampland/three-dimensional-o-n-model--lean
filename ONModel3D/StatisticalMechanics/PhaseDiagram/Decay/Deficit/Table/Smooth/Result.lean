module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth.Line
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Fintype.Pi

/-! Weights on even shifts in the cube of side `2 s` of three dimensions with
bounded mass, supremum and first difference, which keep the value at zero of
all polynomials of degree below `K`, positive/branching.md (3). The powers of
`K` are smaller than on that page. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth

open Finset


/-- The cube of the shifts of size at most `s`. -/
def box (s : ℕ) : Finset (Fin 3 → ℤ) := Fintype.piFinset fun _ => Icc (-(s:ℤ)) s

/-- The properties of the smoothing weights of order `K` at the scale `s`. The three norms are
bounded over every finite set of shifts. -/
structure IsSmoothing (K s : ℕ) (ω : (Fin 3 → ℤ) → ℝ) : Prop where
  support : ∀ x, ω x ≠ 0 → ∀ a, Even (x a) ∧ |x a| ≤ (s:ℤ)
  neg : ∀ x, ω (-x) = ω x
  moment : ∀ P : MvPolynomial (Fin 3) ℝ, P.totalDegree < K →
    ∑ x ∈ box s, ω x * MvPolynomial.eval (fun a => (x a : ℝ)) P = MvPolynomial.eval 0 P
  mass : ∀ X : Finset (Fin 3 → ℤ), ∑ x ∈ X, |ω x| ≤ 8 * (K:ℝ)^3
  sup : ∀ x, |ω x| ≤ 64 * (K:ℝ)^9 / (s:ℝ)^3
  step : ∀ (a : Fin 3) (X : Finset (Fin 3 → ℤ)),
    ∑ x ∈ X, |ω (x + Pi.single a 2) - ω x| ≤ 32 * (K:ℝ)^5 / s

theorem sum_product_le (g : Fin 3 → ℤ → ℝ) (hg : ∀ a x, 0 ≤ g a x) (B : Fin 3 → ℝ)
    (hB : ∀ a (X : Finset ℤ), ∑ x ∈ X, g a x ≤ B a) (X : Finset (Fin 3 → ℤ)) :
    ∑ x ∈ X, ∏ a, g a (x a) ≤ ∏ a, B a := by
  calc ∑ x ∈ X, ∏ a, g a (x a) ≤ ∑ x ∈ Fintype.piFinset fun a => X.image (· a), ∏ a, g a (x a) :=
        sum_le_sum_of_subset_of_nonneg
          (fun x hx => Fintype.mem_piFinset.mpr fun a => mem_image_of_mem (· a) hx)
          fun x _ _ => prod_nonneg fun a _ => hg _ _
    _ = ∏ a, ∑ y ∈ X.image (· a), g a y := (prod_univ_sum _ _).symm
    _ ≤ ∏ a, B a := prod_le_prod₀ (fun a _ => sum_nonneg fun _ _ => hg _ _) fun a _ => hB a _

/-- branching.md (3). -/
theorem smoothing {K s : ℕ} (hK : 1 ≤ K) (hs : 2 * K^2 ≤ s) : ∃ ω, IsSmoothing K s ω := by
  have hK0 : 0 < 2*K^2 := by positivity
  let q := s / (2*K^2)
  have hq : 0 < q := Nat.div_pos hs hK0
  have hqs : 2*(q*K^2) ≤ s := by
    calc 2*(q*K^2) = s/(2*K^2) * (2*K^2) := by ring
      _ ≤ s := Nat.div_mul_le_self _ _
  have hs0 : (0:ℝ) < s := by exact_mod_cast hK0.trans_le hs
  have hq1 : (s:ℝ) ≤ ((q:ℝ)+1) * (2*(K:ℝ)^2) := by
    exact_mod_cast (Nat.lt_div_mul_add hK0 (a := s)).le.trans (by rw [add_mul, one_mul])
  have hinv : ((q:ℝ)+1)⁻¹ ≤ 2*(K:ℝ)^2 / s := by
    rw [inv_le_comm₀ (by positivity) (by positivity), inv_div, div_le_iff₀ (by positivity)]
    exact hq1
  have hsup : ∀ x, |line q K x| ≤ 4*(K:ℝ)^3/s := fun x => (line_sup hq K x).trans (by
    calc 2*(K:ℝ)/(q+1) = 2*K*((q:ℝ)+1)⁻¹ := by ring
      _ ≤ 2*K*(2*(K:ℝ)^2 / s) := mul_le_mul_of_nonneg_left hinv (by positivity)
      _ = _ := by ring)
  have hstep : ∀ X : Finset ℤ, ∑ x ∈ X, |line q K (x+2) - line q K x| ≤ 8*(K:ℝ)^3/s := fun X =>
    (line_step hq K X).trans (by
      calc 4*(K:ℝ)/(q+1) = 4*K*((q:ℝ)+1)⁻¹ := by ring
        _ ≤ 4*K*(2*(K:ℝ)^2 / s) := mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = _ := by ring)
  refine ⟨fun x => ∏ a, line q K (x a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx a
    have h := line_support (prod_ne_zero_iff.mp hx a (mem_univ a))
    exact ⟨h.1, h.2.trans (by exact_mod_cast hqs)⟩
  · intro x
    exact prod_congr rfl fun a _ => line_neg q K (x a)
  · intro P hP
    have hmon : ∀ d ∈ P.support, ∑ x ∈ box s, (∏ a, line q K (x a)) * ∏ a, (x a : ℝ)^(d a) =
        ∏ a, (0:ℝ)^(d a) := by
      intro d hd
      have hda : ∀ a, d a < K := fun a => by
        refine lt_of_le_of_lt ?_ ((MvPolynomial.le_totalDegree hd).trans_lt hP)
        rw [Finsupp.sum_fintype _ _ fun _ => rfl]
        exact single_le_sum (fun _ _ => Nat.zero_le _) (mem_univ a)
      simp only [← prod_mul_distrib]
      rw [box, ← prod_univ_sum _ fun a y => line q K y * (y:ℝ)^(d a)]
      refine prod_congr rfl fun a _ => ?_
      have h := line_moment hq (Icc (-(s:ℤ)) s) (Icc_subset_Icc
        (neg_le_neg (by exact_mod_cast hqs)) (by exact_mod_cast hqs)) (Polynomial.X ^ d a)
        ((Polynomial.degree_X_pow_le _).trans_lt (by exact_mod_cast hda a))
      simpa using h
    simp only [MvPolynomial.eval_eq, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun d hd => ?_
    rw [sum_congr rfl fun x _ => mul_left_comm _ _ _, ← mul_sum, prod_subset (subset_univ d.support) fun a _ ha => by
      rw [Finsupp.notMem_support_iff.mp ha, pow_zero]]
    refine congrArg _ (Eq.trans (sum_congr rfl fun x _ => congrArg _ ?_) (hmon d hd))
    exact prod_subset (subset_univ d.support) fun a _ ha => by
      rw [Finsupp.notMem_support_iff.mp ha, pow_zero]
  · intro X
    simp only [abs_prod]
    refine (sum_product_le (fun _ y => |line q K y|) (fun _ _ => abs_nonneg _) (fun _ => 2*K)
      (fun _ => line_mass hq K) X).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]; ring
  · intro x
    rw [abs_prod]
    refine (prod_le_prod₀ (fun _ _ => abs_nonneg _) fun a _ => hsup (x a)).trans (le_of_eq ?_)
    rw [prod_const, card_univ, Fintype.card_fin]; ring
  · intro a X
    let g : Fin 3 → ℤ → ℝ := fun b y =>
      if b = a then |line q K (y+2) - line q K y| else |line q K y|
    have he : ∀ x : Fin 3 → ℤ, |∏ b, line q K ((x + Pi.single a 2 : Fin 3 → ℤ) b) - ∏ b, line q K (x b)| =
        ∏ b, g b (x b) := by
      intro x
      rw [← mul_prod_erase univ _ (mem_univ a), ← mul_prod_erase univ (fun b => line q K (x b))
        (mem_univ a), ← mul_prod_erase univ (fun b => g b (x b)) (mem_univ a)]
      have h1 : ∏ b ∈ univ.erase a, line q K ((x + Pi.single a 2 : Fin 3 → ℤ) b) =
          ∏ b ∈ univ.erase a, line q K (x b) := prod_congr rfl fun b hb => by
        simp [ne_of_mem_erase hb]
      have h2 : ∏ b ∈ univ.erase a, g b (x b) = ∏ b ∈ univ.erase a, |line q K (x b)| :=
        prod_congr rfl fun b hb => by simp [g, ne_of_mem_erase hb]
      rw [h1, h2, ← sub_mul, abs_mul, abs_prod]
      simp [g]
    simp only [he]
    refine (sum_product_le g (fun b y => by simp only [g]; split_ifs <;> exact abs_nonneg _)
      (fun b => if b = a then 8*(K:ℝ)^3/s else 2*K) (fun b Y => ?_) X).trans (le_of_eq ?_)
    · by_cases hb : b = a
      · simpa [g, hb] using hstep Y
      · simpa [g, hb] using line_mass hq K Y
    · rw [prod_ite, prod_const, prod_const, filter_eq' univ a, ite_eq_left (mem_univ a), card_singleton,
        filter_ne' univ a, card_erase_of_mem (mem_univ a), card_univ, Fintype.card_fin]
      ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Smooth
end
