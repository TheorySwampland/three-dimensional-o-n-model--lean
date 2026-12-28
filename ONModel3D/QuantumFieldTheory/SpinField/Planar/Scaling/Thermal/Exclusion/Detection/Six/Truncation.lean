module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six.Many

/-! Retain the cutoff on the number of recorded components. A
uniform geometric remainder remains available after paying for
the six open connections and all twelve endpoint choices. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six

open StatisticalMechanics MeasureTheory Filter Stress.Fixed.Gap
open Arm (BondState)
open Arm.Band (count record mass_nonneg)
open scoped Classical

variable {A : Finset Site} {s L : ℕ} {μ : ProbabilityMeasure (SpinConfiguration 2)}
    {C δ : ℝ}

theorem weighted_tail (h : Arm.Band.Tail μ A s L C) (hC : 0 ≤ C) (m : ℕ) :
    (∑ ρ : BondState A with m ≤ count s L ρ, toll (count s L ρ) * Arm.Band.mass μ s L ρ) ≤
      2 * C * (1/2 : ℝ)^m := by
  let S := (Finset.univ : Finset (BondState A)).filter fun ρ => m ≤ count s L ρ
  let g (ρ : BondState A) := count s L ρ - m
  let N := S.sup g + 1
  have hn (ρ) (hρ : ρ ∈ S) : g ρ ∈ Finset.range N :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.le_sup (f := g) hρ))
  rw [← Finset.sum_fiberwise_of_maps_to (g := g) hn, mul_assoc, mul_comm (2:ℝ)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_geometric_two_le N) (by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun k _ => ?_
  have hm (ρ) (hρ : ρ ∈ S.filter (fun ρ => g ρ = k)) : count s L ρ = m + k := by
    obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hρ
    exact ((Nat.add_sub_of_le (Finset.mem_filter.mp h₁).2).symm.trans
      (congrArg (m + ·) h₂))
  have he : (∑ ρ ∈ S with g ρ = k, Arm.Band.mass μ s L ρ) ≤ C * (1/1024:ℝ)^(m+k) := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ρ _ _ => mass_nonneg μ s L ρ)).trans
      (h (m+k))
    exact fun ρ hρ => Finset.mem_filter.mpr ⟨Finset.mem_univ _,(hm ρ hρ).ge⟩
  refine (Finset.sum_le_sum (g := fun ρ => (512:ℝ)^(m+k) * Arm.Band.mass μ s L ρ)
    (fun ρ hρ => mul_le_mul_of_nonneg_right
      ((toll_le _).trans_eq (congrArg ((512:ℝ)^·) (hm ρ hρ))) (mass_nonneg μ s L ρ))).trans ?_
  rw [← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [mul_left_comm,← mul_pow,show (512:ℝ) * (1/1024) = 1/2 by norm_num,pow_add,mul_assoc]

theorem truncated (h : Arm.Band.Many μ A s L δ) (ht : Arm.Band.Tail μ A s L C)
    (hC : 0 ≤ C) (hs : 1 ≤ s) (hL : 64*s ≤ L) (m : ℕ) :
    (∑ ω : BondState A with BadSix s L ω ∧ m ≤ count s L (record s L ω), Arm.Band.weight μ ω) ≤
      2 * C * (1/2:ℝ)^m * δ^6 := by
  let S := (Finset.univ : Finset (BondState A)).filter fun ρ => m ≤ count s L ρ
  rw [← Finset.sum_fiberwise_of_maps_to (g := record s L) (t := S)
    (fun _ hω => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hω).2.2⟩)]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (weighted_tail ht hC m) (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun ρ _ => ?_
  refine le_trans ?_ ((pairEstimate h).record_bound hs hL ρ)
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun ω _ _ => Arm.Band.weight_nonneg μ ω)
  intro ω hω
  obtain ⟨h₁,h₂⟩ := Finset.mem_filter.mp hω
  exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,h₂⟩,
    (Finset.mem_filter.mp h₁).2.1⟩

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Exclusion.Detection.Six
