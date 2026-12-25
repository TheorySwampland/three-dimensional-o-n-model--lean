module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Growth.Radius
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic

/-! Sums over a layer of a box for a profile which grows inwards with a power between two
and three: dyadic shells, discovery/tilt/thin.md. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face

open Finset
open Growth
open QuantumFieldTheory.SpinField.NonGaussian.Charge.Tail (radius radius_le)

/-- A geometric sum in both directions. -/
theorem sum_dist {q : ℝ} (hq : 0 < q) (hq' : q < 1) (n b : ℕ) :
    ∑ a ∈ range n, q ^ ((a - b) + (b - a)) ≤ 2 / (1 - q) := by
  have hs := summable_geometric_of_lt_one hq.le hq'
  have hb (s : Finset ℕ) (f : ℕ → ℕ) (hf : Set.InjOn f s) : ∑ a ∈ s, q ^ f a ≤ 1 / (1 - q) := by
    rw [← Finset.sum_image (f := fun k => q ^ k) hf, one_div, ← tsum_geometric_of_lt_one hq.le hq']
    exact hs.sum_le_tsum _ fun _ _ => by positivity
  rw [← Finset.sum_filter_add_sum_filter_not (range n) (fun a => a ≤ b)]
  have h1 := hb ((range n).filter fun a => a ≤ b) (fun a => (a - b) + (b - a)) fun a ha c hc h => by
    have := (Finset.mem_filter.mp ha).2
    have := (Finset.mem_filter.mp hc).2
    simp only at h
    omega
  have h2 := hb ((range n).filter fun a => ¬ a ≤ b) (fun a => (a - b) + (b - a))
    fun a ha c hc h => by
      have := (Finset.mem_filter.mp ha).2
      have := (Finset.mem_filter.mp hc).2
      simp only at h
      omega
  calc _ ≤ 1 / (1 - q) + 1 / (1 - q) := add_le_add h1 h2
    _ = _ := by ring

theorem sum_union_le {f : Site → ℝ} (hf : ∀ z, 0 ≤ f z) (s t : Finset Site) :
    ∑ z ∈ s ∪ t, f z ≤ ∑ z ∈ s, f z + ∑ z ∈ t, f z := by
  rw [← Finset.sum_union_inter]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun z _ => hf z)

theorem sum_cover_le {f : Site → ℝ} (hf : ∀ z, 0 ≤ f z) (s : Finset ℕ) (T : ℕ → Finset Site) :
    ∑ z ∈ s.biUnion T, f z ≤ ∑ a ∈ s, ∑ z ∈ T a, f z := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    exact (sum_union_le hf _ _).trans (by gcongr)

/-- The part of a box with a bounded first coordinate. -/
def layer (m n : ℕ) : Finset Site :=
  Fintype.piFinset fun k => if k = 0 then Icc (-(m:ℤ)) m else Icc (-(n:ℤ)) n

theorem mem_layer {m n : ℕ} {z : Site} :
    z ∈ layer m n ↔ (z 0).natAbs ≤ m ∧ (z 1).natAbs ≤ n ∧ (z 2).natAbs ≤ n := by
  rw [layer, Fintype.mem_piFinset, Fin.forall_fin_succ, Fin.forall_fin_two]
  simp only [ite_true, Fin.succ_ne_zero, ite_false, mem_Icc]
  change _ ∧ (_ ≤ z 1 ∧ z 1 ≤ _) ∧ (_ ≤ z 2 ∧ z 2 ≤ _) ↔ _
  omega

theorem card_layer (m n : ℕ) : (layer m n).card = (2 * m + 1) * (2 * n + 1) ^ 2 := by
  have h (d : ℕ) : ((d : ℤ) + 1 + d).toNat = 2 * d + 1 := by omega
  simp [layer, Fintype.card_piFinset, Fin.prod_univ_three, h, sq, mul_assoc]

/-- The dyadic term is a geometric weight around the thickness. -/
theorem min_power {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) {m : ℕ} (hm : 1 ≤ m) (a : ℕ) :
    min (m:ℝ) (2 ^ a) * ((2:ℝ) ^ (-(2 * η))) ^ a ≤ 2 * (m:ℝ) ^ (1 - 2 * η) *
      ((2:ℝ) ^ (-(2 * η))) ^ ((a - Nat.log 2 m) + (Nat.log 2 m - a)) := by
  set b := Nat.log 2 m
  have hb : (2:ℝ) ^ b ≤ m := by exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hb' : (m:ℝ) ≤ 2 ^ (b + 1) := by exact_mod_cast (Nat.lt_pow_succ_log_self (by omega) m).le
  have hm₀ : (0:ℝ) < m := by exact_mod_cast hm
  have hp (x : ℝ) (n : ℕ) : ((2:ℝ) ^ x) ^ n = (2:ℝ) ^ (x * n) := by
    rw [Real.rpow_mul (by norm_num), Real.rpow_natCast]
  have h2 (n : ℕ) : (2:ℝ) ^ n = (2:ℝ) ^ (n:ℝ) := (Real.rpow_natCast _ _).symm
  rcases le_total a b with h | h
  · have h1 : (a - b) + (b - a) = b - a := by omega
    have h3 : ((2:ℝ) ^ b) ^ (1 - 2 * η) ≤ (m:ℝ) ^ (1 - 2 * η) :=
      Real.rpow_le_rpow (by positivity) hb (by linarith)
    rw [h1, hp, hp, Nat.cast_sub h]
    calc _ ≤ (2:ℝ) ^ a * (2:ℝ) ^ (-(2 * η) * a) := by gcongr; exact min_le_right _ _
      _ = (2:ℝ) ^ ((a:ℝ) * (1 - 2 * η)) := by
        rw [h2, ← Real.rpow_add (by norm_num)]; congr 1; ring
      _ ≤ (2:ℝ) ^ ((b:ℝ) * (1 - 2 * η) + -(2 * η) * (b - a)) := by
        refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
        have : (0:ℝ) ≤ b - a := by rw [sub_nonneg]; exact_mod_cast h
        nlinarith
      _ = ((2:ℝ) ^ b) ^ (1 - 2 * η) * (2:ℝ) ^ (-(2 * η) * (b - a)) := by
        rw [Real.rpow_add (by norm_num), h2 b, ← Real.rpow_mul (by norm_num)]
      _ ≤ 2 * (m:ℝ) ^ (1 - 2 * η) * (2:ℝ) ^ (-(2 * η) * (b - a)) := by
        gcongr
        linarith [Real.rpow_nonneg hm₀.le (1 - 2 * η)]
  · have h1 : (a - b) + (b - a) = a - b := by omega
    have h3 : ((2:ℝ) ^ (b + 1)) ^ (-(2 * η)) ≤ (m:ℝ) ^ (-(2 * η)) :=
      Real.rpow_le_rpow_of_nonpos hm₀ hb' (by linarith)
    rw [h1, hp, hp, Nat.cast_sub h]
    calc _ ≤ (m:ℝ) * (2:ℝ) ^ (-(2 * η) * a) := by gcongr; exact min_le_left _ _
      _ = (m:ℝ) * ((2:ℝ) ^ (2 * η) * ((2:ℝ) ^ (b + 1)) ^ (-(2 * η)) *
          (2:ℝ) ^ (-(2 * η) * (a - b))) := by
        rw [h2 (b + 1), ← Real.rpow_mul (by norm_num), ← Real.rpow_add (by norm_num),
          ← Real.rpow_add (by norm_num)]
        congr 2
        push_cast
        ring
      _ ≤ (m:ℝ) * (2 * (m:ℝ) ^ (-(2 * η)) * (2:ℝ) ^ (-(2 * η) * (a - b))) := by
        gcongr
        exact (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)).trans_eq
          (Real.rpow_one 2)
      _ = _ := by
        rw [show 1 - 2 * η = 1 + -(2 * η) by ring, Real.rpow_add hm₀, Real.rpow_one]
        ring

/-- The sum over a layer of the thickness `m` in a box of the radius `L`. -/
theorem layer_sum {η : ℝ} (hη : 0 < η) (hη' : η ≤ 1/20) : ∃ B : ℝ, 0 < B ∧
    ∀ (f : Site → ℝ) (A : ℝ) (L m : ℕ), 0 ≤ A → 1 ≤ L → 1 ≤ m →
      f 0 ≤ A * (L:ℝ) ^ (2 + 2 * η) →
      (∀ z : Site, 1 ≤ radius z → radius z ≤ L →
        f z ≤ A * ((L:ℝ) / radius z) ^ (2 + 2 * η)) → (∀ z, 0 ≤ f z) →
          ∑ z ∈ box L with (z 0).natAbs ≤ m, f z ≤
            B * A * (L:ℝ) ^ (2 + 2 * η) * (m:ℝ) ^ (1 - 2 * η) := by
  set q : ℝ := (2:ℝ) ^ (-(2 * η)) with hqdef
  have hq : 0 < q := by positivity
  have hq' : q < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith)
  have hq₁ : 0 < 1 - q := by linarith
  refine ⟨1 + 500 * (2 * (2 / (1 - q))), by positivity, fun f A L m hA hL hm h0 h hf => ?_⟩
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hL₀ : (0:ℝ) < L := by exact_mod_cast hL
  have hM : 1 ≤ (m:ℝ) ^ (1 - 2 * η) := Real.one_le_rpow hm₁ (by linarith)
  set X := (L:ℝ) ^ (2 + 2 * η) with hX
  have hX₀ : 0 < X := by positivity
  let n := Nat.log 2 L + 1
  let T (a : ℕ) : Finset Site := {z ∈ layer (min m (2 ^ (a + 1))) (2 ^ (a + 1)) |
    2 ^ a ≤ radius z ∧ radius z ≤ L}
  have hcover : {z ∈ box L | (z 0).natAbs ≤ m} ⊆ {0} ∪ (range n).biUnion T := fun z hz => by
    obtain ⟨hz, hzm⟩ := Finset.mem_filter.mp hz
    have hzL := radius_le.mpr hz
    rcases Nat.eq_zero_or_pos (radius z) with h1 | h1
    · exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (radius_eq_zero.mp h1))
    refine Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨Nat.log 2 (radius z), ?_, ?_⟩)
    · exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.log_mono_right hzL))
    · have h2 := (Nat.lt_pow_succ_log_self (b := 2) (by omega) (radius z)).le
      have h3 (k : Fin 3) := (coord_le z k).trans h2
      exact Finset.mem_filter.mpr ⟨mem_layer.mpr ⟨le_min hzm (h3 0), h3 1, h3 2⟩,
        Nat.pow_log_le_self 2 (by omega), hzL⟩
  have hT (a : ℕ) : ∑ z ∈ T a, f z ≤ 500 * A * X * (min (m:ℝ) (2 ^ a) * q ^ a) := by
    have ha : (0:ℝ) < 2 ^ a := by positivity
    have h1 : ∀ z ∈ T a, f z ≤ A * (X * (((2:ℝ) ^ a) ^ 2)⁻¹ * q ^ a) := fun z hz => by
      obtain ⟨-, h2, h3⟩ := Finset.mem_filter.mp hz
      have h4 : (2:ℝ) ^ a ≤ radius z := by exact_mod_cast h2
      refine (h z (Nat.one_le_two_pow.trans h2) h3).trans (mul_le_mul_of_nonneg_left ?_ hA)
      calc ((L:ℝ) / radius z) ^ (2 + 2 * η) ≤ ((L:ℝ) / 2 ^ a) ^ (2 + 2 * η) :=
            Real.rpow_le_rpow (by positivity) (div_le_div_of_nonneg_left hL₀.le ha h4)
              (by linarith)
        _ = _ := by
          have h5 : q ^ a = ((2:ℝ) ^ a) ^ (-(2 * η)) := by
            rw [hqdef, ← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num),
              ← Real.rpow_mul (by norm_num), mul_comm]
          rw [Real.div_rpow hL₀.le ha.le, Real.rpow_add ha, Real.rpow_two, h5,
            Real.rpow_neg ha.le, ← hX, div_eq_mul_inv, mul_inv, mul_assoc]
    have h2 : ((T a).card : ℝ) ≤ 500 * (min (m:ℝ) (2 ^ a) * ((2:ℝ) ^ a) ^ 2) := by
      have h3 : ((T a).card : ℝ) ≤ (2 * min (m:ℝ) (2 ^ (a+1)) + 1) * (2 * 2 ^ (a+1) + 1) ^ 2 := by
        have h4 := Finset.card_filter_le (layer (min m (2 ^ (a + 1))) (2 ^ (a + 1)))
          fun z => 2 ^ a ≤ radius z ∧ radius z ≤ L
        rw [card_layer] at h4
        exact_mod_cast h4
      have h5 : (1:ℝ) ≤ 2 ^ a := one_le_pow₀ (by norm_num)
      have h6 : 1 ≤ min (m:ℝ) (2 ^ a) := le_min hm₁ h5
      have h7 : min (m:ℝ) (2 ^ (a+1)) ≤ 2 * min (m:ℝ) (2 ^ a) := by
        rw [pow_succ, mul_min_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 2)]
        exact min_le_min (by linarith) (by linarith)
      refine h3.trans ?_
      calc _ ≤ (5 * min (m:ℝ) (2 ^ a)) * (5 * 2 ^ a) ^ 2 := by
            gcongr
            · linarith
            · rw [pow_succ]; linarith
        _ = 125 * (min (m:ℝ) (2 ^ a) * ((2:ℝ) ^ a) ^ 2) := by ring
        _ ≤ _ := by gcongr; norm_num
    refine (Finset.sum_le_card_nsmul _ _ _ h1).trans ?_
    rw [nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right h2 (by positivity)).trans_eq ?_
    field_simp
  calc _ ≤ ∑ z ∈ {0} ∪ (range n).biUnion T, f z :=
        Finset.sum_le_sum_of_subset_of_nonneg hcover fun z _ _ => hf z
    _ ≤ f 0 + ∑ a ∈ range n, ∑ z ∈ T a, f z := by
      refine (sum_union_le hf _ _).trans (add_le_add ?_ (sum_cover_le hf _ _))
      rw [Finset.sum_singleton]
    _ ≤ A * X * (m:ℝ) ^ (1 - 2 * η) + ∑ a ∈ range n, 500 * A * X * (2 * (m:ℝ) ^ (1 - 2 * η) *
        q ^ ((a - Nat.log 2 m) + (Nat.log 2 m - a))) := by
      refine add_le_add (h0.trans (le_mul_of_one_le_right (by positivity) hM))
        (Finset.sum_le_sum fun a _ => (hT a).trans ?_)
      exact mul_le_mul_of_nonneg_left (min_power hη hη' hm a) (by positivity)
    _ ≤ A * X * (m:ℝ) ^ (1 - 2 * η) + 500 * A * X * (2 * (m:ℝ) ^ (1 - 2 * η) *
        (2 / (1 - q))) := by
      simp only [← Finset.mul_sum]
      gcongr
      exact sum_dist hq hq' n _
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Screen.Face
end
