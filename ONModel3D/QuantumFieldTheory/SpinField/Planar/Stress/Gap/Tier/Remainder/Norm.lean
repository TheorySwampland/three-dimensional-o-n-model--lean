module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Tier.Remainder.Flow

/-! # The two ends of the compensated axial square

At short separations the original degree-three bound contributes
only the excess over the flux energy. At large separations the
compensated heat square decreases. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier

open MeasureTheory Filter Set
open Grading (Action Form)
open scoped Topology InnerProductSpace

namespace Residual

variable {E : Type} [AddCommGroup E] [Module ℝ E]
    {A : Action E} {U : Submodule ℝ E} {J : Space → Module.End ℝ E}
    {H : ℝ → Form E} {m : ℕ} {d : ℝ} {a b z : Space} {x y : E}
    (R : Residual A U J H m d)

include R in
theorem axial_bound (hx : x ∈ sector A U m d) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t →
      t^(2*d) * H t x x ≤ B * (1 + t ^ (-2*(3-d))) := by
  by_cases hzero : x = 0
  · subst x
    refine ⟨1,one_pos,fun t ht => ?_⟩
    simp only [map_zero,mul_zero]
    positivity
  obtain ⟨L,hL⟩ := R.heat
  obtain ⟨C,hC⟩ := R.growth _ hx
  obtain ⟨s,hs,he⟩ := mem_nhdsGT_iff_exists_Ioc_subset.mp hC
  let B := |C| + |s^(2*d)*H s x x| + 1
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B,hB,fun t ht => ?_⟩
  rcases le_total t s with h|h
  · have hb : C ≤ B := by unfold B; linarith [le_abs_self C, abs_nonneg (s^(2*d)*H s x x)]
    have hu : H t x x ≤ C * t ^ (-2*(3:ℝ)) := he ⟨ht,h⟩
    calc
      _ ≤ t^(2*d) * (C * t ^ (-2*(3:ℝ))) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = C * t^(-2*(3-d)) := by
        rw [mul_left_comm, ← Real.rpow_add ht]
        congr 2
        ring
      _ ≤ B * (1 + t^(-2*(3-d))) :=
        (mul_le_mul_of_nonneg_right hb (by positivity)).trans
          (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left zero_le_one) hB.le)
  · have hpx := (mem_sector.mp hx).2.1
    have hu : t^(2*d) * H t x x ≤ s^(2*d) * H s x x := hL.weight_anti hpx hzero hs ht h
    have hb : s^(2*d) * H s x x ≤ B := by
      unfold B
      linarith [abs_nonneg C,le_abs_self (s^(2*d)*H s x x)]
    exact hu.trans (hb.trans (le_mul_of_one_le_right hB.le (by
      exact le_add_of_nonneg_right (by positivity))))

theorem K_bound (hx : x ∈ sector A U m d) (i : Fin 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℝ, 0 < t →
      R.K (basis i) (t • basis i) x x ≤ B * (1 + t ^ (-2*(3-d))) := by
  obtain ⟨B,hB,hb⟩ := R.axial_bound (R.oriented i _ hx)
  refine ⟨B,hB,fun t ht => ?_⟩
  rw [R.K_coord i ht hx]
  exact hb t ht

theorem K_definite (hH : ∀ t, 0 < t → Grading.Positive (H t))
    (hx : x ∈ sector A U m d) (hne : x ≠ 0) (i : Fin 3) :
    0 < R.K (basis i) (basis i) x x := by
  have he := R.K_coord i one_pos hx
  rw [one_smul,Real.one_rpow,one_mul] at he
  rw [he]
  exact (hH 1 one_pos).pos _ ((R.orient i).map_ne_zero_iff.mpr hne)

theorem two (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : 0 < ⟪a,z⟫_ℝ) (b : ℝ) :
    0 ≤ R.K a (⟪a,z⟫_ℝ • a) x x + 2*b * R.K a z x y +
      b^2 * R.K a (⟪a,z⟫_ℝ • a) y y := by
  let u := (1/2:ℝ) • z
  let v := turn a u
  have hu : 0 < ⟪a,u⟫_ℝ := by unfold u; rw [real_inner_smul_right]; positivity
  have hv : 0 < ⟪a,v⟫_ℝ := (inner_turn_self ha.unit u).symm ▸ hu
  have hv' : turn a v = u := Submodule.reflection_reflection _ _
  have huv : u + turn a u = ⟪a,z⟫_ℝ • a := by
    rw [turn_formula ha.unit]
    unfold u
    rw [real_inner_smul_right]
    module
  have hvv : v + turn a v = ⟪a,z⟫_ℝ • a := by rw [hv',add_comm]; exact huv
  have hw : u + turn a v = z := by rw [hv']; unfold u; module
  have hw' : v + turn a u = turn a z := by
    calc
      v + turn a u = turn a (u + turn a v) := by rw [map_add,hv']
      _ = turn a z := by rw [hw]
  have hp := R.positive ha 2 ![u,v] (by
    intro i; fin_cases i
    · exact hu
    · exact hv) ![x,b • y] (by
    intro i; fin_cases i
    · exact hx
    · exact (isotype A m d).smul_mem b hy)
  simp only [Fin.sum_univ_two,Matrix.cons_val_zero,Matrix.cons_val_one,huv,hvv,hw,hw',
    map_smul,LinearMap.smul_apply,smul_eq_mul,R.K_swap ha hx hy] at hp
  linarith

theorem absolute_K (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : 0 < ⟪a,z⟫_ℝ) :
    |R.K a z x y| ≤
      (R.K a (⟪a,z⟫_ℝ • a) x x + R.K a (⟪a,z⟫_ℝ • a) y y) / 2 := by
  apply abs_le.mpr
  constructor
  · linarith [R.two ha hx hy hz 1]
  · linarith [R.two ha hx hy hz (-1)]

theorem absolute_F (ha : Normal a) (hx : x ∈ isotype A m d) (hy : y ∈ isotype A m d)
    (hz : 0 < ⟪a,z⟫_ℝ) :
    |R.F z x y| ≤ (R.K a (⟪a,z⟫_ℝ • a) x x +
      R.K a (⟪a,z⟫_ℝ • a) (R.C a y) (R.C a y)) / 2 := by
  have h := R.absolute_K ha hx (R.C_mem ha hy) hz
  rw [R.K_apply, R.C_squared ha hy, map_smul,smul_eq_mul,abs_mul,abs_pow,abs_neg,abs_one,
    one_pow,one_mul] at h
  exact h

theorem axis_size (hx : x ∈ sector A U m d) (hy : y ∈ sector A U m d) (i : Fin 3) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : Space, 0 < ⟪basis i,w⟫_ℝ →
      |R.F w x y| ≤ B * (1 + ⟪basis i,w⟫_ℝ ^ (-2*(3-d))) := by
  obtain ⟨B,hB,hb⟩ := R.K_bound hx i
  obtain ⟨D,hD,hd⟩ := R.K_bound (R.C_sector (basis i) hy) i
  refine ⟨(B+D)/2, by positivity, fun w hw => ?_⟩
  refine (R.absolute_F (.coord i) hx.2 hy.2 hw).trans ?_
  linarith [hb _ hw, hd _ hw]

private theorem maximal (z : Space) :
    ∃ i : Fin 3, ‖z‖ / 2 ≤ |⟪basis i,z⟫_ℝ| := by
  obtain ⟨i,_,hi⟩ := Finset.exists_max_image Finset.univ (fun j => |z j|) Finset.univ_nonempty
  have hs : ‖z‖^2 ≤ 3 * |z i|^2 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    calc
      _ ≤ ∑ _ : Fin 3, |z i|^2 := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _) (hi j hj) _
      _ = _ := by simp
  refine ⟨i,?_⟩
  rw [basis, EuclideanSpace.inner_single_left, map_one, one_mul]
  nlinarith [norm_nonneg z,abs_nonneg (z i)]

private theorem scale_bound {k t s : ℝ} (hk : k ≤ 0) (ht : 0 < t) (hs : t/2 ≤ s) :
    1 + s^k ≤ (1+(2^k)⁻¹) * (1+t^k) := by
  have he := Real.rpow_le_rpow_of_nonpos (half_pos ht) hs hk
  rw [Real.div_rpow ht.le (by norm_num : (0:ℝ) ≤ 2), div_eq_mul_inv] at he
  nlinarith [show 0 < t ^ k by positivity, show 0 < ((2:ℝ)^k)⁻¹ by positivity]

theorem one_side (hx : x ∈ sector A U m d) (hy : y ∈ sector A U m d) :
    ∃ B : ℝ, 0 < B ∧ ∀ w : Space, w ≠ 0 → ∀ i : Fin 3, ‖w‖ / 2 ≤ ⟪basis i,w⟫_ℝ →
      |R.F w x y| ≤ B * (1 + ‖w‖ ^ (-2*(3-d))) := by
  choose D hd hb using R.axis_size hx hy
  let k := -2*(3-d)
  have hk : k ≤ 0 := by unfold k; linarith [R.ceiling]
  have hD : 0 < ∑ j, D j := Finset.sum_pos (fun i _ => hd i) Finset.univ_nonempty
  refine ⟨(∑ j, D j) * (1+(2^k)⁻¹),by positivity,fun w hw i hi => ?_⟩
  refine (hb i w ((half_pos (norm_pos_iff.mpr hw)).trans_le hi)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul
    (Finset.single_le_sum (f := D) (fun j _ => (hd j).le) (Finset.mem_univ i))
    (scale_bound hk (norm_pos_iff.mpr hw) hi)
    (by have := (half_pos (norm_pos_iff.mpr hw)).trans_le hi; positivity) hD.le

theorem F_growth (hx : x ∈ sector A U m d) (hy : y ∈ sector A U m d) :
    Growth (3-d) (fun z => R.F z x y) := by
  obtain ⟨B,hB,hb⟩ := R.one_side hx hy
  obtain ⟨D,hD,hd⟩ := R.one_side hy hx
  refine ⟨sub_nonneg.mpr R.ceiling, fun z hz => (R.analytic _ hx.2 _ hy.2 _ hz).continuousAt,
    max B D, lt_max_of_lt_left hB, ?_⟩
  intro z hz
  obtain ⟨i,hi⟩ := maximal z
  rcases le_total 0 ⟪basis i,z⟫_ℝ with h|h
  · rw [abs_of_nonneg h] at hi
    exact (hb z hz i hi).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · rw [abs_of_nonpos h] at hi
    have he := hd (-z) (neg_ne_zero.mpr hz) i (by rw [norm_neg,inner_neg_right]; exact hi)
    rw [R.F_exchange hy.2 hx.2, norm_neg] at he
    exact he.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))

end Residual

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Tier
end
