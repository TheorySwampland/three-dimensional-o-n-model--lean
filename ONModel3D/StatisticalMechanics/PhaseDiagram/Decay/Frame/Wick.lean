module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame.Amplitude
public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Flat.Wick
import Mathlib.Tactic.Linarith

/-! The output P2. Under quadratic growth of the susceptibility the four-point
function of all bounded charged windows tends to its Wick value along all radii,
plateau/drift.md. A radius between two powers of two is compared with the lower one. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame

open Filter MeasureTheory
open Combine (Quadratic)
open Tensor (IsWick cumulant)
open scoped Topology

variable {N : ℕ+} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {i j : Fin N}

theorem dyadic_wick (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) : IsWick i j ν fun n => 2 ^ n :=
  Flat.wick_of_flat hN h hij strictMono_id (loss_step_tendsto hN h hq)

/-- Windows extended by zero to a larger set. -/
theorem sum_extend {S T : Finset Site} (hS : S ⊆ T) (f g h k : Site → ℝ)
    (K : Site → Site → Site → Site → ℝ) :
    ∑ u ∈ S, ∑ v ∈ S, ∑ x ∈ S, ∑ y ∈ S, f u * g v * h x * k y * K u v x y =
      ∑ u ∈ T, ∑ v ∈ T, ∑ x ∈ T, ∑ y ∈ T, (if u ∈ S then f u else 0) *
        (if v ∈ S then g v else 0) * (if x ∈ S then h x else 0) *
          (if y ∈ S then k y else 0) * K u v x y := by
  refine Finset.sum_subset_zero_on_sdiff hS (fun u hu => ?_) fun u hu => ?_
  · simp [(Finset.mem_sdiff.mp hu).2]
  refine Finset.sum_subset_zero_on_sdiff hS (fun v hv => ?_) fun v hv => ?_
  · simp [(Finset.mem_sdiff.mp hv).2]
  refine Finset.sum_subset_zero_on_sdiff hS (fun x hx => ?_) fun x hx => ?_
  · simp [(Finset.mem_sdiff.mp hx).2]
  refine Finset.sum_subset_zero_on_sdiff hS (fun y hy => ?_) fun y hy => ?_
  · simp [(Finset.mem_sdiff.mp hy).2]
  rw [ite_eq_left hu, ite_eq_left hv, ite_eq_left hx, ite_eq_left hy]

/-- The Wick property along all radii. -/
theorem wick (hN : 2 ≤ N.val) (h : Threshold.BoundaryState β ν) (hij : i ≠ j)
    (hq : Quadratic ν) : Ratio.Far.Wick i j ν := by
  obtain ⟨A, hA, ht⟩ := amplitude hN h hij hq
  intro L ε hε
  have hm : Tendsto (Nat.log 2) atTop atTop := tendsto_atTop.mpr fun b =>
    (eventually_ge_atTop (2 ^ b)).mono fun n hn => Nat.le_log_of_pow_le one_lt_two hn
  have hpow : Tendsto (fun n : ℕ => 2 ^ n) atTop atTop := tendsto_pow_atTop_atTop_of_one_lt one_lt_two
  filter_upwards [hm.eventually (dyadic_wick hN h hij hq (2 * L) (ε / 16) (by positivity)),
    ht.eventually (lt_mem_nhds (half_lt_self hA)),
    (hpow.comp hm).eventually (ht.eventually (gt_mem_nhds (by linarith : A < 2 * A))),
    eventually_ge_atTop 1] with R h₁ h₂ h₃ hR f g l k hf hg hl hk
  set r := 2 ^ Nat.log 2 R
  have hr : r ≤ R := Nat.pow_log_le_self 2 (by omega)
  have hr' : R ≤ 2 * r := by
    have := Nat.lt_pow_succ_log_self one_lt_two R
    rw [pow_succ] at this
    omega
  have hb : box (L * R) ⊆ box (2 * L * r) := by
    intro x hx
    rw [Pressure.box_mem_iff] at hx ⊢
    intro a
    have h₄ : ((L * R : ℕ) : ℤ) ≤ ((2 * L * r : ℕ) : ℤ) := by exact_mod_cast (by nlinarith)
    exact ⟨by linarith [(hx a).1], by linarith [(hx a).2]⟩
  have hcut (w : Site → ℝ) (hw : ∀ x, |w x| ≤ 1) (x : Site) :
      |if x ∈ box (L * R) then w x else 0| ≤ 1 := by
    split_ifs
    · exact hw x
    · simp
  rw [sum_extend hb]
  refine (h₁ _ _ _ _ (hcut f hf) (hcut g hg) (hcut l hl) (hcut k hk)).trans ?_
  have hr₀ : (0 : ℝ) < r := by positivity
  have hrR : (r : ℝ) ≤ R := by exact_mod_cast hr
  have h₅ := Growth.axial_pos h hij r
  have h₆ : (r : ℝ) ^ 6 * axial i j ν r ≤ 4 * (R ^ 6 * axial i j ν R) := by
    calc
      (r : ℝ) ^ 6 * axial i j ν r = r ^ 5 * (r * axial i j ν r) := by ring
      _ ≤ R ^ 5 * (4 * (R * axial i j ν R)) := by
        refine mul_le_mul (pow_le_pow_left₀ hr₀.le hrR 5) ?_ (by positivity) (by positivity)
        have : (r : ℝ) * axial i j ν r < 2 * A := h₃
        linarith
      _ = _ := by ring
  calc
    _ ≤ ε / 16 * (4 * (R ^ 6 * axial i j ν R)) ^ 2 := by gcongr
    _ = _ := by ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Frame
