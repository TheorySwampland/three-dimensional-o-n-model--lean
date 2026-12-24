module

public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Result
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Pair
public import ONModel3D.StatisticalMechanics.Stiffness.Retain.Detour
public import ONModel3D.StatisticalMechanics.Stiffness.Twist.Shell
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A local form of the detour around the blocks. The gradient of a function at the
representatives, with the square of the weights, is paid by the energy near the
bonds, continuity/road.md (11) and continuity/strip-tail.md (2). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip

open MeasureTheory
open Color
open Mark (Axes)
open Retain (HasReach HasRetainedSet obstacle low region mem_region agent agent_jump reach
  one_le_weight conductance conductance_ge conductance_nonneg)
open Stiffness.Geometry (Tame)
open QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram
open scoped Classical ENNReal

variable {N : ℕ+} {β t : ℝ} {E : Axes N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {η : SpinConfiguration N}

/-- One threshold for which the obstacle has finite blocks and the retained set has
all its properties. -/
theorem exists_regular (hβ : 0 < β) (hν : IsPhase β ν) (ha : IsAligned E ν) : ∃ t : ℝ, 0 < t ∧
    HasRetainedSet β E ν t ∧ ∀ᵐ η ∂(shade E ν).toMeasure,
      Tame (obstacle β E t η η) ∧ ∀ x, HasReach (obstacle β E t η η) x := by
  obtain ⟨t₀, c, ht₀, hc, h⟩ := Retain.exists_sparse hβ hν ha
  obtain ⟨t₁, ht₁, h'⟩ := Retain.exists_retained hβ hν ha
  let t := min t₀ t₁
  have ht : 0 < t := lt_min ht₀ ht₁
  have hs : Retain.IsSparse (shade E ν).toMeasure (fun η => obstacle β E t η η) (3 * 1) 6 c :=
    h t ht (min_le_left _ _) (shade E ν).toMeasure id id 1 measurable_id measurable_id ENNReal.one_ne_top
      (by rw [Measure.map_id, one_smul]) (by rw [Measure.map_id, one_smul])
  refine ⟨t, ht, h' t ht (min_le_right _ _), ?_⟩
  obtain ⟨_, _, h2⟩ := Retain.exists_reach (C := 6) (by norm_num) hc
  filter_upwards [Retain.ae_tame (C := 6) (by norm_num) hc hs.finite hs.short,
    ae_all_iff.mpr fun x => (h2 hs x).1] with η h1 h2
  exact ⟨h1, h2⟩

/-- The bonds within distance b + 2 of a set of bonds. -/
def around (b : ℕ) (F : Finset LatticeBond) : Finset LatticeBond :=
  F.biUnion fun e => move e.1 (box (b + 2)) ×ˢ (Finset.univ : Finset (Fin 3))

/-- The constant of the row sums of the inverse fourth power. -/
def rowConst : ℝ := ∑' x : Site, (Twist.weight x ^ 4)⁻¹

theorem rowConst_nonneg : 0 ≤ rowConst := tsum_nonneg fun x => by positivity

theorem bond_row_le (F : Finset LatticeBond) (y : Site) :
    ∑ e ∈ F, (Twist.weight (e.1 - y) ^ 4)⁻¹ ≤ 3 * rowConst := by
  have h0 (x : Site) : 0 ≤ (Twist.weight x ^ 4)⁻¹ := by positivity
  let P := F.image Prod.fst
  calc ∑ e ∈ F, (Twist.weight (e.1 - y) ^ 4)⁻¹
      ≤ ∑ e ∈ P ×ˢ (Finset.univ : Finset (Fin 3)), (Twist.weight (e.1 - y) ^ 4)⁻¹ :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun e he => Finset.mem_product.mpr
          ⟨Finset.mem_image_of_mem _ he, Finset.mem_univ _⟩) fun e _ _ => h0 _
    _ = 3 * ∑ x ∈ P, (Twist.weight (x - y) ^ 4)⁻¹ := by
        rw [Finset.sum_product, Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp
    _ ≤ 3 * rowConst := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        have h1 := Twist.summable_inv_four.comp_injective (sub_left_injective (b := y))
        exact (h1.sum_le_tsum P fun x _ => h0 _).trans_eq
          ((Equiv.subRight y).tsum_eq fun x => (Twist.weight x ^ 4)⁻¹)

/-- The local form of the detour. -/
theorem detour_local (hβ : 0 < β) (ht : 0 < t) (hD : Tame (obstacle β E t η η))
    (hr : ∀ x, HasReach (obstacle β E t η η) x) {b : ℕ} {F : Finset LatticeBond}
    (hb : ∀ e ∈ F, Retain.weight (obstacle β E t η η) e ≤ b) (u : Site → ℝ) :
    ∑ e ∈ F, (u (agent (obstacle β E t η η) (target e)) - u (agent (obstacle β E t η η) e.1)) ^ 2 /
        Retain.weight (obstacle β E t η η) e ^ 2 ≤
      3 * rowConst * (2 * β * t ^ 2)⁻¹ *
        ∑ f ∈ around b F, conductance β E η f * (u (target f) - u f.1) ^ 2 := by
  let D := obstacle β E t η η
  let L := low β E t η η
  let g (f : LatticeBond) := (u (target f) - u f.1) ^ 2
  let k (e f : LatticeBond) : ℝ := (Twist.weight (e.1 - f.1) ^ 4)⁻¹
  have hk (e f) : 0 ≤ k e f := by positivity
  have hg (f) : 0 ≤ g f := sq_nonneg _
  have hc : (0:ℝ) < 2 * β * t ^ 2 := by positivity
  have hone (e) (he : e ∈ F) : (u (agent D (target e)) - u (agent D e.1)) ^ 2 / Retain.weight D e ^ 2 ≤
      ∑ f ∈ around b F, k e f * ((2 * β * t ^ 2)⁻¹ * (conductance β E η f * g f)) := by
    have h1 := agent_jump (L := L) hD e (hr _) u
    let r : ℝ := reach D e.1
    have hr0 : 0 ≤ r := Nat.cast_nonneg _
    have hw : Retain.weight D e = 3 * (2 * r + 5) ^ 6 := rfl
    have hrb : reach D e.1 ≤ b := by
      have h2 := hb e he
      change Retain.weight D e ≤ b at h2
      rw [hw] at h2
      have h3 : r ≤ (2 * r + 5) ^ 6 := (by linarith : r ≤ 2 * r + 5).trans
        (le_self_pow₀ (by linarith) (by norm_num))
      have h4 : ((reach D e.1 : ℕ) : ℝ) ≤ b := by
        change r ≤ b
        linarith
      exact_mod_cast h4
    have hsub : region L e.1 ⊆ around b F := fun f hf => by
      refine Finset.mem_biUnion.mpr ⟨e, he, Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩⟩
      rw [Scalar.mem_cell_iff, dist_comm]
      refine (mem_region.mp hf).1.trans ?_
      change ((reach D e.1 + 2 : ℕ) : ℝ) ≤ _
      exact_mod_cast Nat.add_le_add_right hrb 2
    rw [div_le_iff₀ (by rw [hw]; positivity)]
    refine h1.trans ?_
    change (2 * r + 5) ^ 3 * ∑ f ∈ region L e.1, g f ≤ _
    rw [Finset.mul_sum, Finset.sum_mul]
    refine le_trans (Finset.sum_le_sum fun f hf => ?_) (Finset.sum_le_sum_of_subset_of_nonneg hsub
      fun f _ _ => mul_nonneg (mul_nonneg (hk e f) (mul_nonneg (inv_nonneg.mpr hc.le)
        (mul_nonneg (conductance_nonneg hβ.le E η f) (hg f)))) (sq_nonneg _))
    obtain ⟨h2, -, h3, h4⟩ := mem_region.mp hf
    have h5 := conductance_ge hβ.le ht.le h3 h4
    have h6 : g f ≤ (2 * β * t ^ 2)⁻¹ * (conductance β E η f * g f) := by
      rw [← mul_assoc, ← div_eq_inv_mul]
      exact le_mul_of_one_le_left (hg f) ((one_le_div hc).mpr h5)
    have h7 : (2 * r + 5) ^ 3 ≤ k e f * (3 * (2 * r + 5) ^ 6) ^ 2 := by
      have h8 : Twist.weight (e.1 - f.1) ≤ 2 * r + 5 := by
        have h9 : dist e.1 f.1 ≤ r + 2 := by
          change dist e.1 f.1 ≤ ((reach D e.1 + 2 : ℕ) : ℝ) at h2
          push_cast at h2
          exact h2
        rw [Twist.weight, ← dist_eq_norm]
        linarith
      have h9 : 0 < Twist.weight (e.1 - f.1) := by
        rw [Twist.weight]
        positivity
      rw [← div_eq_inv_mul, le_div_iff₀ (by positivity)]
      have h10 := pow_le_pow_left₀ h9.le h8 4
      have h11 : (1:ℝ) ≤ 2 * r + 5 := by linarith
      calc (2 * r + 5) ^ 3 * Twist.weight (e.1 - f.1) ^ 4 ≤ (2 * r + 5) ^ 3 * (2 * r + 5) ^ 4 := by gcongr
        _ = (2 * r + 5) ^ 7 := by ring
        _ ≤ (2 * r + 5) ^ 12 := pow_le_pow_right₀ h11 (by norm_num)
        _ ≤ (3 * (2 * r + 5) ^ 6) ^ 2 := by
          have : 0 ≤ (2 * r + 5) ^ 12 := by positivity
          nlinarith
    rw [hw]
    calc (2 * r + 5) ^ 3 * g f ≤ (k e f * (3 * (2 * r + 5) ^ 6) ^ 2) *
          ((2 * β * t ^ 2)⁻¹ * (conductance β E η f * g f)) := mul_le_mul h7 h6 (hg f) (by positivity)
      _ = _ := by ring
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_le_sum fun f _ => ?_
  rw [← Finset.sum_mul]
  refine (mul_le_mul_of_nonneg_right (bond_row_le F f.1) (mul_nonneg (inv_nonneg.mpr hc.le)
    (mul_nonneg (conductance_nonneg hβ.le E η f) (hg f)))).trans_eq ?_
  ring

end QFTModel.ONModel3D.StatisticalMechanics.Stiffness.Strip
end
