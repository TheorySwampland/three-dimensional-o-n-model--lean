module

public import ONModel3D.StatisticalMechanics.Stiffness.Slab.Prism
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import ONModel3D.StatisticalMechanics.ExternalField.Decay.Result
import Mathlib.Analysis.SpecialFunctions.Exponential

/-! Exponential decay of the transverse kernel of a periodic prism in a field,
uniformly in the periods. The second moment is therefore carried by a fixed
box of lattice sites up to a small error. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab

open MeasureTheory PhaseDiagram LeeYang
open FixedCenter.Large (prismMap)

variable {N : ℕ+} {i j : Fin N} {β h r : ℝ} {L M : ℕ} [NeZero L] [NeZero M]


/-- The distance from the origin on the prism. -/
def reach (z : ZMod L × Plate M) : ℝ :=
  |(z.1.valMinAbs : ℝ)| + (|(z.2.1.valMinAbs : ℝ)| + |(z.2.2.valMinAbs : ℝ)|)

omit [NeZero L] [NeZero M] in
theorem reach_nonneg (z : ZMod L × Plate M) : 0 ≤ reach z := by
  unfold reach
  positivity

omit [NeZero L] in
theorem abs_step (a : ZMod L) : |(|(a.valMinAbs : ℝ)| - |((a+1).valMinAbs : ℝ)|)| ≤ 1 := by
  have h1 : (1 : ZMod L).valMinAbs.natAbs ≤ 1 := by
    rcases Nat.eq_zero_or_pos L with rfl | hL
    · simp
    · have : NeZero L := ⟨hL.ne'⟩
      rw [ZMod.valMinAbs_natAbs_eq_min]
      refine (min_le_left _ _).trans ?_
      rw [ZMod.val_one_eq_one_mod]
      exact Nat.mod_le _ _
  have h2 : (a+1).valMinAbs.natAbs ≤ a.valMinAbs.natAbs + 1 :=
    (ZMod.natAbs_valMinAbs_add_le a 1).trans ((Int.natAbs_add_le _ _).trans (by omega))
  have h3 : a.valMinAbs.natAbs ≤ (a+1).valMinAbs.natAbs + 1 := by
    have h4 := (ZMod.natAbs_valMinAbs_add_le (a+1) (-1)).trans (Int.natAbs_add_le _ _)
    rw [add_neg_cancel_right, ZMod.natAbs_valMinAbs_neg] at h4
    omega
  have hc (b : ZMod L) : |(b.valMinAbs : ℝ)| = (b.valMinAbs.natAbs : ℝ) := by
    rw [Nat.cast_natAbs, Int.cast_abs]
  rw [hc, hc, abs_le]
  have h2' : ((a+1).valMinAbs.natAbs : ℝ) ≤ a.valMinAbs.natAbs + 1 := by exact_mod_cast h2
  have h3' : (a.valMinAbs.natAbs : ℝ) ≤ (a+1).valMinAbs.natAbs + 1 := by exact_mod_cast h3
  constructor <;> linarith only [h2', h3']

omit [NeZero L] [NeZero M] in
theorem reach_step (z : ZMod L × Plate M) (d : Fin 3) :
    |reach z - reach (FixedCenter.Large.target (prismMap L M) (z,d))| ≤ 1 := by
  by_cases h0 : d = 0
  · rw [h0, show FixedCenter.Large.target (prismMap L M) (z,0) = (z.1+1,z.2) from target_time z.1 z.2,
      reach, reach, add_sub_add_right_eq_sub]
    exact abs_step z.1
  · rw [show FixedCenter.Large.target (prismMap L M) (z,d) = (z.1,z.2+lateral d) from
      target_lateral z.1 z.2 h0, reach, reach, add_sub_add_left_eq_sub]
    rcases (show d = 1 ∨ d = 2 by omega) with rfl | rfl
    · have h1 : z.2 + lateral 1 = (z.2.1 + 1, z.2.2) := by simp [lateral, Prod.ext_iff]
      rw [h1, add_sub_add_right_eq_sub]
      exact abs_step z.2.1
    · have h1 : z.2 + lateral 2 = (z.2.1, z.2.2 + 1) := by simp [lateral, Prod.ext_iff]
      rw [h1, add_sub_add_left_eq_sub]
      exact abs_step z.2.2

theorem torusKernel_nonneg (hij : i ≠ j) (hβ : 0 ≤ β) (z : ZMod L × Plate M) :
    0 ≤ torusKernel (N := N) i j β h (prismMap L M) z := kernel_nonneg hij (fun _ => hβ) _ _

/-- A weighted sum of the kernel with a bound independent of the periods. -/
theorem weighted_sum_le (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 < h) (hr : 0 ≤ r)
    (hs : 12 * (β * (Real.exp r - 1)) ≤ h) :
    ∑ z : ZMod L × Plate M, Real.exp (r * reach z) * torusKernel (N := N) i j β h (prismMap L M) z ≤
      2 / h := by
  let p := prismMap L M
  let f (z : ZMod L × Plate M) := Real.exp (r * reach z)
  let Q := torusKernel (N := N) i j β h p
  have hQ : ∀ z, 0 ≤ Q z := torusKernel_nonneg hij hβ
  have hr1 : 0 ≤ Real.exp r - 1 := sub_nonneg.mpr (Real.one_le_exp hr)
  have hc (z : ZMod L × Plate M) : kernel (N := N) i j Prod.fst (FixedCenter.Large.target p)
      (fun _ => β) (fun _ => h) z 0 = Q z := kernel_comm _ _
  have h1 := kernel_row (N := N) (u := Prod.fst) (v := FixedCenter.Large.target p) (J := fun _ => β)
    (h := fun _ => h) hij (fun _ => hβ) (f := f) (fun z => (Real.exp_pos _).le) 0
  simp only [hc] at h1
  have h0 : f 0 = 1 := by simp [f, reach]
  have h2 : ∑ e : (ZMod L × Plate M) × Fin 3, β * |f e.1 - f (FixedCenter.Large.target p e)| *
      (Q e.1 + Q (FixedCenter.Large.target p e)) ≤ β * (Real.exp r - 1) * (6 * ∑ z, f z * Q z) := by
    have h3 (e : (ZMod L × Plate M) × Fin 3) : β * |f e.1 - f (FixedCenter.Large.target p e)| *
        (Q e.1 + Q (FixedCenter.Large.target p e)) ≤ β * (Real.exp r - 1) *
          (f e.1 * Q e.1 + f (FixedCenter.Large.target p e) * Q (FixedCenter.Large.target p e)) := by
      have h4 := ExternalField.Decay.exp_gap hr (reach_step e.1 e.2)
      have h5 := ExternalField.Decay.exp_gap hr
        ((abs_sub_comm _ _).trans_le (reach_step e.1 e.2))
      rw [abs_sub_comm] at h5
      have h6 := add_le_add (mul_le_mul_of_nonneg_right h4 (hQ e.1))
        (mul_le_mul_of_nonneg_right h5 (hQ (FixedCenter.Large.target p e)))
      have h7 := mul_le_mul_of_nonneg_left h6 hβ
      refine le_trans (le_of_eq ?_) (h7.trans (le_of_eq ?_)) <;> ring
    refine (Finset.sum_le_sum fun e _ => h3 e).trans (le_of_eq ?_)
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    have h8 : ∑ e : (ZMod L × Plate M) × Fin 3, f e.1 * Q e.1 = 3 * ∑ z, f z * Q z := by
      rw [Fintype.sum_prod_type, Finset.mul_sum]
      simp
    have h9 : ∑ e : (ZMod L × Plate M) × Fin 3, f (FixedCenter.Large.target p e) *
        Q (FixedCenter.Large.target p e) = 3 * ∑ z, f z * Q z := by
      rw [Fintype.sum_prod_type_right]
      have h10 (d : Fin 3) : ∑ z : ZMod L × Plate M, f (FixedCenter.Large.target p (z,d)) *
          Q (FixedCenter.Large.target p (z,d)) = ∑ z, f z * Q z :=
        Equiv.sum_comp (Equiv.addRight (p (Pi.single d 1))) fun z => f z * Q z
      simp [h10]
    rw [h8, h9]
    ring
  refine ExternalField.Decay.absorb hh (Finset.sum_nonneg fun z _ =>
    mul_nonneg (Real.exp_pos _).le (hQ z)) hs ?_
  have h3 : h * ∑ z, f z * Q z = ∑ z, f z * (h * Q z) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by ring
  refine h3.trans_le (h1.trans ?_)
  rw [h0]
  exact add_le_add le_rfl h2

/-- The representative of a point of the prism closest to the origin. -/
def lift (z : ZMod L × Plate M) : Site := ![z.1.valMinAbs, z.2.1.valMinAbs, z.2.2.valMinAbs]

omit [NeZero L] [NeZero M] in
theorem map_lift (z : ZMod L × Plate M) : prismMap L M (lift z) = z := by
  simp [prismMap, lift]

omit [NeZero L] [NeZero M] in
/-- A point close to the origin has its representative in the box. -/
theorem lift_mem_box {z : ZMod L × Plate M} {R : ℕ} (hz' : reach z ≤ R) : lift z ∈ box R := by
  refine (Pressure.box_mem_iff _ _).mpr fun d => abs_le.mp ?_
  have h3 : |((lift z d : ℤ) : ℝ)| ≤ R := by
    refine le_trans ?_ hz'
    unfold reach
    have a1 := abs_nonneg (z.1.valMinAbs : ℝ)
    have a2 := abs_nonneg (z.2.1.valMinAbs : ℝ)
    have a3 := abs_nonneg (z.2.2.valMinAbs : ℝ)
    fin_cases d
    · change |(z.1.valMinAbs : ℝ)| ≤ _
      linarith only [a2, a3]
    · change |(z.2.1.valMinAbs : ℝ)| ≤ _
      linarith only [a1, a3]
    · change |(z.2.2.valMinAbs : ℝ)| ≤ _
      linarith only [a1, a2]
  exact_mod_cast h3

/-- The second moment is carried by a box. -/
theorem timeMoment_le_box (hij : i ≠ j) (hβ : 0 ≤ β) (hh : 0 < h) (hr : 0 < r)
    (hs : 12 * (β * (Real.exp r - 1)) ≤ h) {R : ℕ} (hR : 1 ≤ R) :
    timeMoment (N := N) i j β h L M ≤
      ∑ x ∈ box R, (x 0 : ℝ)^2 * torusKernel (N := N) i j β h (prismMap L M) (prismMap L M x) +
        12 / (r^3 * h * R) := by
  classical
  let Q := torusKernel (N := N) i j β h (prismMap L M)
  have hQ : ∀ z, 0 ≤ Q z := torusKernel_nonneg hij hβ
  have hR0 : (0:ℝ) < R := Nat.cast_pos.mpr hR
  let S := Finset.univ.filter fun z : ZMod L × Plate M => reach z ≤ R
  have h1 : ∑ z ∈ S, (z.1.valMinAbs : ℝ)^2 * Q z ≤
      ∑ x ∈ box R, (x 0 : ℝ)^2 * Q (prismMap L M x) := by
    have hinj : Set.InjOn (lift (L := L) (M := M)) S := fun z _ z' _ he => by
      rw [← map_lift z, he, map_lift]
    have h2 : ∑ z ∈ S, (z.1.valMinAbs : ℝ)^2 * Q z =
        ∑ x ∈ S.image lift, (x 0 : ℝ)^2 * Q (prismMap L M x) := by
      rw [Finset.sum_image hinj]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [map_lift]
      rfl
    rw [h2]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_)
      fun x _ _ => mul_nonneg (sq_nonneg _) (hQ _)
    obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
    exact lift_mem_box (Finset.mem_filter.mp hz).2
  have h2 : ∑ z ∈ Finset.univ.filter (fun z : ZMod L × Plate M => ¬reach z ≤ R),
      (z.1.valMinAbs : ℝ)^2 * Q z ≤ 12 / (r^3 * h * R) := by
    have h3 (z : ZMod L × Plate M) (hz : ¬reach z ≤ R) : (z.1.valMinAbs : ℝ)^2 * Q z ≤
        6 / (r^3 * R) * (Real.exp (r * reach z) * Q z) := by
      have hz' := not_le.mp hz
      have h4 := Real.pow_div_factorial_le_exp (r * reach z) (mul_nonneg hr.le (reach_nonneg z)) 3
      have h5 : (z.1.valMinAbs : ℝ)^2 ≤ reach z^2 := by
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (le_add_of_nonneg_right (by positivity)) 2
      rw [← mul_assoc]
      refine mul_le_mul_of_nonneg_right (h5.trans ?_) (hQ z)
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have h6 : (Nat.factorial 3 : ℝ) = 6 := by norm_num [Nat.factorial]
      rw [h6, div_le_iff₀ (by norm_num), mul_pow] at h4
      have h7 : reach z^2 * (r^3 * R) ≤ r^3 * reach z^3 := by
        have h8 := mul_le_mul_of_nonneg_left hz'.le
          (show 0 ≤ r^3 * reach z^2 by positivity)
        linarith only [h8]
      linarith only [h4, h7]
    refine (Finset.sum_le_sum fun z hz => h3 z (Finset.mem_filter.mp hz).2).trans ?_
    rw [← Finset.mul_sum]
    have h4 := (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.filter_subset (fun z : ZMod L × Plate M => ¬reach z ≤ R) Finset.univ)
        fun z _ _ => mul_nonneg (Real.exp_pos (r * reach z)).le (hQ z)).trans
          (weighted_sum_le (N := N) (L := L) (M := M) hij hβ hh hr.le hs)
    refine (mul_le_mul_of_nonneg_left h4 (by positivity)).trans_eq ?_
    field_simp
    norm_num
  rw [timeMoment, ← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun z : ZMod L × Plate M => reach z ≤ R)]
  exact add_le_add h1 h2

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Slab
end
