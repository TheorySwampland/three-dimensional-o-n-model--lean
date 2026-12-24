module

public import ONModel3D.StatisticalMechanics.Stiffness.Deficit.Brick
public import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Analysis.Normed.Group.InfiniteSum

/-! The double sum of a summable kernel over a large block is at most the
number of sites times the full sum, up to a small error per site. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit

open Filter

variable {a : Fin 3 → ℕ} {C : Site → ℝ}


/-- The sites at distance at least `R` from the boundary of a block. -/
def core (R : ℕ) (a : Fin 3 → ℕ) : Finset Site :=
  Fintype.piFinset fun k => Finset.Ico (R:ℤ) (a k - R)

theorem core_subset (R : ℕ) (a : Fin 3 → ℕ) : core R a ⊆ brick a := by
  refine Fintype.piFinset_subset _ _ fun k => Finset.Ico_subset_Ico (by omega) (by omega)

theorem card_core {R H : ℕ} (hR : 2 * R ≤ H) (hH : 0 < H) (ha : ∀ k, H ≤ a k) :
    (∏ k, (a k : ℝ)) * (1 - 6 * R / H) ≤ (core R a).card := by
  have hH0 : (0:ℝ) < H := Nat.cast_pos.mpr hH
  have h1 : ((core R a).card : ℝ) = ∏ k, ((a k : ℝ) - 2 * R) := by
    rw [core, Fintype.card_piFinset]
    push_cast
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [Int.card_Ico]
    have h2 : (((a k : ℤ) - R - R).toNat : ℤ) = a k - R - R :=
      Int.toNat_of_nonneg (by have := ha k; omega)
    have h3 : (((a k : ℤ) - R - R).toNat : ℝ) = a k - R - R := by exact_mod_cast h2
    rw [h3]
    ring
  have hq : 2 * (R:ℝ) / H ≤ 1 := (div_le_one hH0).mpr (by exact_mod_cast hR)
  have h2 (k : Fin 3) : (a k : ℝ) * (1 - 2 * R / H) ≤ a k - 2 * R := by
    have h3 : (H:ℝ) ≤ a k := by exact_mod_cast ha k
    have h4 : 2 * (R:ℝ) ≤ a k * (2 * R / H) := by
      rw [mul_div_assoc', le_div_iff₀ hH0]
      nlinarith only [h3, (Nat.cast_nonneg R : (0:ℝ) ≤ R)]
    linarith only [h4]
  have h3 := one_add_mul_le_pow (a := -(2 * (R:ℝ) / H)) (by linarith only [hq]) 3
  rw [h1]
  refine le_trans ?_ (Finset.prod_le_prod₀ (fun k _ => mul_nonneg (Nat.cast_nonneg (a k))
    (sub_nonneg.mpr hq)) fun k _ => h2 k)
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  refine mul_le_mul_of_nonneg_left ?_ (Finset.prod_nonneg fun k _ => Nat.cast_nonneg _)
  rw [← sub_eq_add_neg] at h3
  refine le_trans (le_of_eq ?_) h3
  push_cast
  ring

theorem exists_brick_sum_le (hs : Summable C) {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ, ∀ a : Fin 3 → ℕ, (∀ k, H ≤ a k) →
      ∑ x ∈ brick a, ∑ y ∈ brick a, C (y - x) ≤ (∏ k, (a k : ℝ)) * (∑' z, C z + ε) := by
  classical
  let S := ∑' z, C z
  let A := ∑' z, |C z|
  have hSA : |S| ≤ A := by simpa only [Real.norm_eq_abs] using norm_tsum_le_tsum_norm hs.norm
  have hA : 0 ≤ A := (abs_nonneg _).trans hSA
  obtain ⟨F, hF⟩ := eventually_atTop.mp
    (hs.hasSum.eventually (gt_mem_nhds (lt_add_of_pos_right S (half_pos hε))))
  obtain ⟨R, hR⟩ : ∃ R : ℕ, ∀ z ∈ F, ∀ k, |z k| ≤ R := by
    refine ⟨F.sup fun z => ∑ k, (z k).natAbs, fun z hz k => ?_⟩
    have h1 : (z k).natAbs ≤ ∑ k, (z k).natAbs :=
      Finset.single_le_sum (f := fun k => (z k).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ k)
    have h2 : ∑ k, (z k).natAbs ≤ F.sup fun z => ∑ k, (z k).natAbs :=
      Finset.le_sup (f := fun z : Site => ∑ k, (z k).natAbs) hz
    rw [Int.abs_eq_natAbs]
    exact_mod_cast h1.trans h2
  obtain ⟨H, hH⟩ := exists_nat_gt (max (2 * (R:ℝ)) (24 * R * A / ε))
  have hH1 : 2 * (R:ℝ) < H := (le_max_left _ _).trans_lt hH
  have hH0 : (0:ℝ) < H := (by positivity : (0:ℝ) ≤ 2 * R).trans_lt hH1
  have hH2 : 6 * (R:ℝ) / H * (2 * A) ≤ ε / 2 := by
    have h1 := (div_lt_iff₀ hε).mp ((le_max_right _ _).trans_lt hH)
    rw [div_mul_eq_mul_div, div_le_iff₀ hH0]
    linarith only [h1]
  refine ⟨H, fun a ha => ?_⟩
  let V := ∏ k, (a k : ℝ)
  have hV : 0 ≤ V := Finset.prod_nonneg fun k _ => Nat.cast_nonneg _
  have hc : V * (1 - 6 * R / H) ≤ (core R a).card :=
    card_core (by exact_mod_cast hH1.le) (Nat.cast_pos.mp hH0) ha
  have hr (x : Site) : ∑ y ∈ brick a, C (y - x) = ∑ z ∈ (brick a).image fun y => y - x, C z := by
    rw [Finset.sum_image (sub_left_injective (b := x)).injOn]
  have h1 (x : Site) (hx : x ∈ core R a) : ∑ y ∈ brick a, C (y - x) ≤ S + ε / 2 := by
    rw [hr]
    refine (hF _ fun z hz => Finset.mem_image.mpr ⟨z + x, ?_, add_sub_cancel_right _ _⟩).le
    refine mem_brick.mpr fun k => ?_
    have h2 := abs_le.mp (hR z hz k)
    have h3 := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp hx k)
    rw [Pi.add_apply]
    omega
  have h2 (x : Site) : ∑ y ∈ brick a, C (y - x) ≤ A := by
    rw [hr]
    exact (Finset.sum_le_sum fun z _ => le_abs_self _).trans
      (hs.abs.sum_le_tsum _ fun z _ => abs_nonneg _)
  have hb : (brick a).card = (core R a).card + (brick a \ core R a).card := by
    rw [add_comm, Finset.card_sdiff_add_card_eq_card (core_subset R a)]
  have hb' : V = (core R a).card + ((brick a \ core R a).card : ℝ) := by
    rw [card_brick] at hb
    have h9 := congrArg (Nat.cast (R := ℝ)) hb
    push_cast at h9
    exact h9
  rw [← Finset.sum_sdiff (core_subset R a)]
  have h3 := Finset.sum_le_card_nsmul (brick a \ core R a)
    (fun x => ∑ y ∈ brick a, C (y - x)) A fun x _ => h2 x
  have h4 := Finset.sum_le_card_nsmul (core R a)
    (fun x => ∑ y ∈ brick a, C (y - x)) (S + ε / 2) h1
  rw [nsmul_eq_mul] at h3 h4
  let n := ((brick a \ core R a).card : ℝ)
  have hn : n ≤ V * (6 * R / H) := by
    have h5 : V = (core R a).card + n := hb'
    linarith only [hc, h5]
  have hn0 : 0 ≤ n := Nat.cast_nonneg _
  have h5 : n * (2 * A) ≤ V * (ε / 2) := by
    refine (mul_le_mul_of_nonneg_right hn (by positivity)).trans ?_
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hH2 hV
  have h6 : n * A - n * (S + ε / 2) ≤ n * (2 * A) := by
    have h7 := mul_le_mul_of_nonneg_left (abs_le.mp hSA).1 hn0
    have h8 := mul_nonneg hn0 (half_pos hε).le
    linarith only [h7, h8]
  have h7 : ((core R a).card : ℝ) * (S + ε / 2) = V * (S + ε / 2) - n * (S + ε / 2) := by
    rw [hb']
    ring
  change n * A ≥ _ at h3
  change _ ≤ V * (S + ε)
  linarith only [h3, h4, h5, h6, h7]

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Deficit
end
