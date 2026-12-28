module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest.Radius
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import ONModel3D.StatisticalMechanics.Stiffness.Compact.Local

/-! Sum a spatial label at fixed earlier positions. The scale L obeys
(N+1)L^3 = R^3, so the union of the N possible early-neighbor balls has
bounded mass in the lattice volume unit even when N is large. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Real

variable {I : Type} [Fintype I] {R N : ℕ} {L t : ℝ}

/-- A common lattice box for thermal edges and magnetic slots. The
extra lattice direction can be fixed for a magnetic insertion. -/
def domain (M R : ℕ) : Finset LatticeBond := box ((M+1)*R) ×ˢ Finset.univ

def volumeFactor (M : ℕ) : ℝ := (2 * ((M+1:ℕ) : ℝ) + 1)^3 * 3

theorem volumeFactor_pos (M : ℕ) : 0 < volumeFactor M := by
  unfold volumeFactor
  positivity

theorem domain_card (M : ℕ) (hR : 0 < R) :
    ((domain M R).card : ℝ) ≤ volumeFactor M * (R : ℝ)^3 := by
  have h := Stiffness.Compact.box_card_le (M+1) hR
  rw [domain,Finset.card_product,Finset.card_univ,Fintype.card_fin,Nat.cast_mul,volumeFactor,
    mul_right_comm _ 3]
  exact mul_le_mul h (by norm_num) (by positivity) (by positivity)

theorem ball_card (s : Finset LatticeBond) (p : LatticeBond) (hL : 0 ≤ L) :
    ((s.filter fun z => gap z p ≤ L).card : ℝ) ≤ 81 * L^3 := by
  by_cases hl : 1 ≤ L
  · have hsub : s.filter (fun z => gap z p ≤ L) ⊆
        move p.1 (box ⌊L⌋₊) ×ˢ (Finset.univ : Finset (Fin 3)) := by
      intro z hz
      have h := (Finset.mem_filter.mp hz).2
      have hm : z.1 - p.1 ∈ box ⌊L⌋₊ := by
        rw [Critical.mem_box_norm]
        unfold gap at h
        linarith only [h,Nat.lt_floor_add_one L]
      exact Finset.mem_product.mpr ⟨by simpa using (mem_move p.1 _).mpr hm,Finset.mem_univ _⟩
    refine (Nat.cast_le.mpr (Finset.card_le_card hsub)).trans ?_
    rw [Finset.card_product,move,Finset.card_map,Pressure.box_card,Finset.card_univ,Fintype.card_fin]
    push_cast
    have he : 2 * (⌊L⌋₊ : ℝ) + 1 ≤ 3*L := by linarith only [hl,Nat.floor_le hL]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) he 3)
      (by norm_num : (0:ℝ) ≤ 3)).trans_eq (by ring)
  rw [Finset.filter_false_of_mem (fun z _ h => hl ((gap_one z p).trans h)),
    Finset.card_empty,Nat.cast_zero]
  positivity

/-- The characteristic spacing of N+1 marks in the observation box. -/
def spacing (R N : ℕ) : ℝ := R / size N ^ (1/3:ℝ)

theorem spacing_pos (hR : 0 < R) (N : ℕ) : 0 < spacing R N :=
  div_pos (Nat.cast_pos.mpr hR) (rpow_pos_of_pos (size_pos _) _)

theorem spacing_le (R N : ℕ) : spacing R N ≤ R :=
  div_le_self (Nat.cast_nonneg _) (Real.one_le_rpow (one_le_size _) (by norm_num))

theorem spacing_cube (R N : ℕ) : size N * spacing R N ^ 3 = (R : ℝ)^3 := by
  have hn := size_pos N
  rw [spacing,div_pow,← Real.rpow_mul_natCast hn.le]
  norm_num
  exact mul_div_cancel₀ _ hn.ne'

private theorem cube_exp (x t : ℝ) : (x / exp t)^3 = x^3 * exp (-3*t) := by
  rw [div_pow,div_eq_mul_inv,neg_mul,Real.exp_neg,
    show (3:ℝ)*t = (↑(3:ℕ) : ℝ) * t by norm_num,Real.exp_natCast_mul]

theorem parent_tail (s : Finset LatticeBond) (p : LatticeBond) (hR : 0 < R) (ht : 0 < t) :
    ((s.filter fun z => t ≤ height R (gap z p)).card : ℝ) ≤
      (81 * (R : ℝ)^3) * exp (-3*t) := by
  simp_rw [le_height ht (Nat.cast_pos.mpr hR) (gap_pos _ _)]
  exact (ball_card s p (by positivity : (0:ℝ) ≤ R / exp t)).trans_eq
    (by rw [cube_exp,mul_assoc])

variable [DecidableEq I]

theorem seen_tail (s : Finset LatticeBond) (order : I → ℕ) (x : I → LatticeBond)
    (i : I) (hR : 0 < R) (ht : 0 < t) :
    ((s.filter fun z => t ≤ seen (2*spacing R (Fintype.card I)) order
      (Function.update x i z) i).card : ℝ) ≤ (648 * (R : ℝ)^3) * exp (-3*t) := by
  let N := Fintype.card I
  let L := spacing R N
  let D (j : I) := s.filter fun z => gap z (x j) ≤ 2*L / exp t
  have hL : 0 < L := spacing_pos hR N
  have hs : s.filter (fun z => t ≤ seen (2*L) order (Function.update x i z) i) ⊆
      Finset.univ.biUnion D := by
    intro z hz
    obtain ⟨j,hj,hg⟩ := (seen_le_iff ht (mul_pos zero_lt_two hL)).mp
      (Finset.mem_filter.mp hz).2
    have hji : j ≠ i := ne_of_apply_ne order hj.ne
    rw [Function.update_self,Function.update_of_ne hji] at hg
    exact Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,Finset.mem_filter.mpr
      ⟨(Finset.mem_filter.mp hz).1,hg⟩⟩
  refine (Nat.cast_le.mpr ((Finset.card_le_card hs).trans Finset.card_biUnion_le)).trans ?_
  rw [Nat.cast_sum]
  refine (Finset.sum_le_card_nsmul _ _ _ (fun j _ =>
    ball_card s (x j) (by positivity : 0 ≤ 2*L / exp t))).trans ?_
  rw [nsmul_eq_mul, Finset.card_univ, cube_exp]
  have he : (Fintype.card I : ℝ) ≤ size N := le_add_of_nonneg_left zero_le_one
  refine (mul_le_mul_of_nonneg_right he (by positivity)).trans_eq ?_
  rw [show (R : ℝ)^3 = size N * L^3 from (spacing_cube R N).symm]
  ring

/-- Uniform one-label integration constant. -/
def cost (M : ℕ) (a : ℝ) : ℝ := 2 * volumeFactor M + 729 * a / (3-a)

theorem cost_pos (M : ℕ) {a : ℝ} (ha : 0 < a) (ha' : a < 3) : 0 < cost M a := by
  have h := volumeFactor_pos M
  have hp := sub_pos.mpr ha'
  unfold cost
  positivity

/-- The product of a parent link and the extra allocation of a root
can be estimated using a single maximum. -/
theorem integrate_max (M : ℕ) (order : I → ℕ) (x : I → LatticeBond)
    (i : I) (p : LatticeBond) (hR : 0 < R) {a : ℝ} (ha : 0 ≤ a) (ha' : a < 3) :
    ∑ z ∈ domain M R, exp (a * max (height R (gap z p))
      (seen (2*spacing R (Fintype.card I)) order (Function.update x i z) i)) ≤
      cost M a * (R : ℝ)^3 := by
  let L := 2 * spacing R (Fintype.card I)
  let f (z : LatticeBond) := height R (gap z p)
  let g (z : LatticeBond) := seen L order (Function.update x i z) i
  have hf := sum_exp_of_count (f := f) (fun _ => height_nonneg ..) ha ha'
    (fun _ ht => parent_tail (domain M R) p hR ht)
  have hg := sum_exp_of_count (f := g) (fun _ => seen_nonneg ..) ha ha'
    (fun _ ht => seen_tail (domain M R) order x i hR ht)
  have hu (z : LatticeBond) :
      exp (a * max (f z) (g z)) ≤ exp (a * f z) + exp (a * g z) := by
    rcases le_total (f z) (g z) with h | h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left (exp_pos _).le
    rw [max_eq_left h]
    exact le_add_of_nonneg_right (exp_pos _).le
  refine (Finset.sum_le_sum (fun z _ => hu z)).trans ?_
  rw [Finset.sum_add_distrib]
  refine (add_le_add hf hg).trans ?_
  rw [cost,add_mul,add_add_add_comm]
  exact add_le_add (by linarith only [domain_card M hR]) (le_of_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Forest
end
