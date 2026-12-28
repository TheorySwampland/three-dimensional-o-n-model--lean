module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Jet
public import Mathlib.Order.Filter.Curry
import Mathlib.Topology.Order.DenselyOrdered

/-! At each nonzero arc parameter, take the limit of visits first.
Dilation by two isolates every homogeneous term in a fixed truncation.
This works for vector coefficients without a compactness assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction

open Asymptotics Filter Finset
open scoped Topology

variable {σ E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {l : Filter σ}

def testing (l : Filter σ) := (𝓝[≠] (0 : ℝ)).curry l

def power (n : ℕ) (x : ℝ × σ) : ℝ := x.1 ^ n

theorem visits : Tendsto Prod.snd (testing l) l :=
  tendsto_snd.mono_left curry_le_prod

theorem parameter : Tendsto Prod.fst (testing l) (𝓝 (0:ℝ)) :=
  (tendsto_fst.mono_left curry_le_prod).mono_right nhdsWithin_le_nhds

theorem next (m : ℕ) : power (σ := σ) (m+1) =o[testing l] power m :=
  (isLittleO_pow_pow (Nat.lt_succ_self m)).comp_tendsto parameter

/-- For a fixed exponent on either side any quantity vanishing in the
visit limit pays the entire cost of the power of the arc parameter. -/
theorem negligible {u : σ → E} (hu : Tendsto u l (𝓝 0)) (i n : ℕ) :
    (fun x => power i x • u x.2) =o[testing l] power n := by
  apply Asymptotics.IsLittleO.of_bound
  intro c hc
  refine eventually_curry_iff.mpr ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  exact ((hu.const_smul (t^i)).norm.eventually_le_const
    (show ‖t^i • (0:E)‖ < c * ‖t^n‖ by
      rw [smul_zero, norm_zero]
      exact mul_pos hc (norm_pos_iff.mpr (pow_ne_zero _ ht'))))

private theorem scale : Tendsto (fun x : ℝ × σ => (2 * x.1, x.2)) (testing l) (testing l) := by
  have ht : Tendsto (fun t : ℝ => 2 * t) (𝓝[≠] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [mul_zero, id_eq] using
        ((tendsto_nhdsWithin_of_tendsto_nhds tendsto_id).const_mul (2:ℝ) :
          Tendsto (fun t : ℝ => 2*t) (𝓝[≠] 0) (𝓝 (2*0)))
    filter_upwards [self_mem_nhdsWithin] with t ht
    exact mul_ne_zero two_ne_zero ht
  intro s hs
  exact ht.eventually (mem_curry_iff.mp hs)

private theorem summand {s : Finset ℕ} {n : ℕ} {u : ℕ → σ → E}
    (h : (fun x => ∑ i ∈ s, power i x • u i x.2) =o[testing l] power n) :
    ∀ i ∈ s, (fun x => power i x • u i x.2) =o[testing l] power n := by
  classical
  induction s using Finset.induction_on generalizing u with
  | empty => simp
  | @insert j s hj ih =>
    let v (i : ℕ) (a : σ) := ((2:ℝ)^i - 2^j) • u i a
    have he : (fun x => ∑ i ∈ s, power i x • v i x.2) =o[testing l] power n := by
      have hu := h.comp_tendsto scale
      have ht : (fun x : ℝ × σ => ∑ i ∈ insert j s, (2 * x.1)^i • u i x.2)
          =o[testing l] power n := by
        apply (isLittleO_const_smul_right (pow_ne_zero n (two_ne_zero : (2:ℝ) ≠ 0))).mp
        simpa only [Function.comp_def, power, mul_pow, smul_eq_mul] using hu
      refine (ht.sub (h.const_smul_left ((2:ℝ)^j))).congr_left fun x => ?_
      rw [Pi.smul_apply, smul_sum, ← sum_sub_distrib, sum_insert hj]
      simp only [mul_pow, mul_smul, power, sub_self, zero_add]
      refine sum_congr rfl fun i _ => ?_
      unfold v
      rw [smul_comm (x.1 ^ i), sub_smul]
    have hh (i : ℕ) (hi : i ∈ s) : (fun x => power i x • u i x.2) =o[testing l] power n := by
      have hn : (2:ℝ)^i - 2^j ≠ 0 := sub_ne_zero.mpr
        ((pow_right_strictMono₀ (show (1:ℝ) < 2 by norm_num)).injective.ne
          (show i ≠ j from fun he => hj (he ▸ hi)))
      apply (isLittleO_const_smul_left hn).mp
      exact (ih he i hi).congr_left fun x => smul_comm _ _ _
    intro i hi
    rcases mem_insert.mp hi with rfl | hi
    · have hs := IsLittleO.fun_sum (A := fun i (x : ℝ × σ) => power i x • u i x.2) hh
      exact (h.sub hs).congr_left fun x => by rw [sum_insert hj, add_sub_cancel_right]
    exact hh i hi

/-- Read the coefficient of a polynomial in the iterated limit. The
unknown coefficients may live in any real normed space. -/
theorem extract {m : ℕ} {u : ℕ → σ → E}
    (h : (fun x => ∑ i ∈ range (m+1), power i x • u i x.2) =o[testing l] power m)
    {i : ℕ} (hi : i ≤ m) : Tendsto (u i) l (𝓝 0) := by
  have hu := summand h i (mem_range.mpr (Nat.lt_succ_of_le hi))
  have hp : power (σ := σ) m =O[testing l] power i := by
    rcases hi.eq_or_lt with rfl | hi
    · exact isBigO_refl _ _
    exact ((isLittleO_pow_pow hi).comp_tendsto parameter).isBigO
  have ht := (hu.trans_isBigO hp).tendsto_inv_smul_nhds_zero
  intro s hs
  obtain ⟨t, hne, he⟩ := (Eventually.and (show ∀ᶠ t : ℝ in 𝓝[≠] 0, t ≠ 0 from self_mem_nhdsWithin) (eventually_curry_iff.mp
    (ht.eventually hs))).exists
  refine he.mono fun a ha => ?_
  simpa only [power, inv_smul_smul₀ (pow_ne_zero i (show t ≠ 0 from hne))] using! ha

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Restriction
end
