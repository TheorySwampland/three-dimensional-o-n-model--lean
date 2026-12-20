module

public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell
import all ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal.Shell
import ONModel3D.StatisticalMechanics.Cylinder
import Mathlib.Analysis.PSeries
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Convolution of two inverse-square weights, continuity/scalar-variance/signal.md,
equation (6). Group points by their closer endpoint, then sum the
fourth-power tail in shells about that endpoint. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar

open QuantumFieldTheory.SpinField.Critical (contactWeight contactWeight_nonneg mem_box_norm)
open QuantumFieldTheory.SpinField.OrderedPhase.Longitudinal
  (contactWeight_sq_box contactWeight_sq_shell)

private theorem fourth_shell (m : ℕ) :
    (∑ z ∈ box (m+1) \ box m, contactWeight z ^ 4) ≤ 26 * (((m+1:ℕ) : ℝ)^2)⁻¹ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (contactWeight_sq_shell m) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun z hz => ?_
  have h := lt_of_not_ge (mt mem_box_norm.mpr (Finset.mem_sdiff.mp hz).2)
  have hw : contactWeight z ≤ ((m+1:ℕ) : ℝ)⁻¹ := by
    rw [Nat.cast_succ, add_comm]
    exact inv_anti₀ (by positivity) (add_le_add_right h.le _)
  rw [show (4:ℕ) = 2+2 by rfl, pow_add, ← inv_pow]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (contactWeight_nonneg z) hw 2) (sq_nonneg _)

private theorem fourth_tail {r : ℕ} (T : Finset Site) (ht : ∀ z ∈ T, z ∉ box r) :
    (∑ z ∈ T, contactWeight z ^ 4) ≤ 52 / (1 + (r : ℝ)) := by
  let F (m : ℕ) := ∑ z ∈ box m, contactWeight z ^ 4
  have h (m : ℕ) (hm : r ≤ m) :
      F m - F r ≤ 26 * ∑ i ∈ Finset.Ioc r m, ((i : ℝ)^2)⁻¹ := by
    induction m, hm using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
      have he : F (m+1) - F m ≤ 26 * (((m+1:ℕ) : ℝ)^2)⁻¹ := by
        unfold F
        rw [← Finset.sum_sdiff_eq_sub (Pressure.box_succ m)]
        exact fourth_shell m
      rw [Finset.sum_Ioc_succ_top hm, mul_add]
      exact (sub_add_sub_cancel (F (m+1)) (F m) (F r)).symm.trans_le
        ((add_le_add he ih).trans_eq (add_comm _ _))
  obtain ⟨m,hm,hT⟩ := ((Filter.eventually_ge_atTop r).and (eventually_subset_box T)).exists
  have hr : box r ⊆ box m := (monotone_nat_of_le_succ Pressure.box_succ) hm
  have hsub : T ⊆ box m \ box r :=
    fun z hz => Finset.mem_sdiff.mpr ⟨hT hz, ht z hz⟩
  refine (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)).trans ?_
  rw [Finset.sum_sdiff_eq_sub hr]
  refine (h m hm).trans ?_
  rw [← Finset.Ioo_add_one_right_eq_Ioc]
  exact (mul_le_mul_of_nonneg_left (sum_Ioo_inv_sq_le r (m+1)) (by norm_num : (0:ℝ) ≤ 26)).trans_eq
    (by rw [add_comm 1]; ring)

private theorem closer_sum (S : Finset Site) (x y : Site)
    (hs : ∀ z ∈ S, dist x z ≤ dist y z) :
    (∑ z ∈ S, contactWeight (x-z)^2 * contactWeight (y-z)^2) ≤ 260 / (1 + dist x y) := by
  let r := ⌈dist x y⌉₊
  have hle : dist x y ≤ (r : ℝ) := Nat.le_ceil _
  have hlt : (r : ℝ) < dist x y + 1 := Nat.ceil_lt_add_one dist_nonneg
  have hi (T : Finset Site) : Set.InjOn (fun z => x-z) (T : Set Site) :=
    fun _ _ _ _ he => sub_right_injective he
  have hnear (z : Site) (hz : z ∈ S) :
      contactWeight (y-z)^2 ≤ 4 / (1 + dist x y)^2 := by
    have ht : 1 + dist x y ≤ 2 * (1 + dist y z) := by
      linarith only [dist_triangle_right x y z, hs z hz]
    rw [contactWeight, ← dist_eq_norm, inv_pow, inv_eq_one_div,
      div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact (pow_le_pow_left₀ (by positivity) ht 2).trans_eq (by ring)
  rw [← Finset.sum_filter_add_sum_filter_not S (fun z => x-z ∈ box r)]
  have hplus : 0 < 1 + dist x y := by positivity
  calc
    _ ≤ 208 / (1 + dist x y) + 52 / (1 + dist x y) := by
      apply add_le_add
      · let T := S.filter (fun z => x-z ∈ box r)
        have ht : T.image (fun z => x-z) ⊆ box r :=
          Finset.image_subset_iff.mpr fun z hz => (Finset.mem_filter.mp hz).2
        have hsum : (∑ z ∈ T, contactWeight (x-z)^2) ≤ 26 * ((r:ℝ)+1) := by
          rw [← Finset.sum_image (f := fun w => contactWeight w ^ 2) (hi T)]
          exact (Finset.sum_le_sum_of_subset_of_nonneg ht (fun _ _ _ => sq_nonneg _)).trans
            (contactWeight_sq_box r)
        calc
          _ ≤ ∑ z ∈ T, contactWeight (x-z)^2 * (4 / (1 + dist x y)^2) := by
            refine Finset.sum_le_sum fun z hz => mul_le_mul_of_nonneg_left
              (hnear z (Finset.mem_filter.mp hz).1) (sq_nonneg _)
          _ ≤ (26 * ((r:ℝ)+1)) * (4 / (1 + dist x y)^2) := by
            rw [← Finset.sum_mul]
            exact mul_le_mul_of_nonneg_right hsum (by positivity)
          _ ≤ _ := by
            field_simp
            linarith [dist_nonneg (x := x) (y := y)]
      · let T := S.filter (fun z => x-z ∉ box r)
        have ht : ∀ w ∈ T.image (fun z => x-z), w ∉ box r := by
          intro w hw
          obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp hw
          exact (Finset.mem_filter.mp hz).2
        calc
          _ ≤ ∑ z ∈ T, contactWeight (x-z)^4 := by
            refine Finset.sum_le_sum fun z hz => ?_
            have hxy := hs z (Finset.mem_filter.mp hz).1
            rw [dist_eq_norm, dist_eq_norm] at hxy
            have hw : contactWeight (y-z) ≤ contactWeight (x-z) :=
              inv_anti₀ (by positivity) (add_le_add_right hxy _)
            rw [show (4:ℕ) = 2+2 by rfl, pow_add]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (contactWeight_nonneg _) hw 2)
              (sq_nonneg _)
          _ ≤ 52 / (1 + (r : ℝ)) := by
            rw [← Finset.sum_image (f := fun w => contactWeight w ^ 4) (hi T)]
            exact fourth_tail _ ht
          _ ≤ _ := div_le_div_of_nonneg_left (by norm_num) hplus (add_le_add_right hle _)
    _ = _ := by ring

theorem convolution_le (S : Finset Site) (x y : Site) :
    (∑ z ∈ S, ((1 + dist x z)^2)⁻¹ * ((1 + dist y z)^2)⁻¹) ≤
      520 / (1 + dist x y) := by
  have hx := closer_sum (S.filter fun z => dist x z ≤ dist y z) x y
    (fun _ hz => (Finset.mem_filter.mp hz).2)
  have hy := closer_sum (S.filter fun z => ¬ dist x z ≤ dist y z) y x
    (fun _ hz => le_of_not_ge (Finset.mem_filter.mp hz).2)
  rw [dist_comm y x] at hy
  simp_rw [mul_comm (contactWeight (y-_)^2)] at hy
  have h := add_le_add hx hy
  rw [Finset.sum_filter_add_sum_filter_not] at h
  simp only [contactWeight, inv_pow, ← dist_eq_norm] at h
  exact h.trans_eq (by ring)

theorem exists_convolution_bound : ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset Site) (x y : Site),
    (∑ z ∈ S, ((1 + dist x z)^2)⁻¹ * ((1 + dist y z)^2)⁻¹) ≤ C / (1 + dist x y) :=
  ⟨520, by norm_num, convolution_le⟩

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Scalar
