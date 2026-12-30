module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned.Spike.Wall
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shell.Cross
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Square
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The free mean of a kept reading in a cube N cells wide. A small mirror
norm at a fixed distance passes to the wall at distance N with any power. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned

open MeasureTheory Filter Finset StatisticalMechanics NonGaussian
open Stress.Fixed (prediction)
open Stress.Fixed.Construction (freeCube prediction_le_integral)
open Stress.Fixed.Shell (mirror mirror_nonneg transfers)
open Stress.Fixed.Construction.Displacement (InBox mirror_antitone)
open QFTInfra.LatticeMaximalCorrelation (axisReflection)
open scoped Topology
local notation "Ω" => SpinConfiguration 2

variable {ν : ProbabilityMeasure Ω} {m L k : ℕ} {H ε δ : ℝ}

private theorem mirror_mirror (i : Fin 3) (x : Site) : axisReflection i 0 (axisReflection i 0 x) = x := by
  funext j
  by_cases h : j = i <;> simp [axisReflection,h]

private theorem item_reflect (ν : ProbabilityMeasure Ω) (m : ℕ) (i : Fin 3) (u : Site) (σ : Ω) :
    item ν m u (σ ∘ axisReflection i 0) = item ν m (axisReflection i 0 u) σ := by
  have h : StatisticalMechanics.shift (cellAt m u) (σ ∘ axisReflection i 0) =
      StatisticalMechanics.shift (cellAt m (axisReflection i 0 u)) σ ∘ axisReflection i 0 := by
    funext x
    refine congrArg σ (funext fun j => ?_)
    by_cases hj : j = i
    · subst hj
      simp only [axisReflection,Function.update_self,Pi.add_apply,cellAt_apply]
      ring
    · simp only [axisReflection,Function.update_of_ne hj,Pi.add_apply,cellAt_apply]
  rw [item,h,level_reflect]
  rfl

private theorem near_reflect (ν : ProbabilityMeasure Ω) (m L : ℕ) (i : Fin 3) (σ : Ω) :
    near ν m L (σ ∘ axisReflection i 0) = near ν m L σ := by
  have hb (u : Site) (hu : u ∈ box L) : axisReflection i 0 u ∈ box L := mem_box_iff.mpr fun j => by
    have h := mem_box_iff.mp hu j
    by_cases hj : j = i
    · subst hj
      simp only [axisReflection,Function.update_self]
      omega
    · simpa only [axisReflection,Function.update_of_ne hj] using h
  exact sum_bij' (fun u _ => axisReflection i 0 u) (fun u _ => axisReflection i 0 u) hb hb (fun u _ => mirror_mirror i u)
    (fun u _ => mirror_mirror i u) fun u _ => item_reflect ν m i u σ

private theorem kept_mirror (A : ℕ) (σ : Ω) : kept ν m L k H ε δ (σ ∘ axisReflection 2 (2*(A*(2*m+1) : ℕ))) =
    kept ν m L k H ε δ (StatisticalMechanics.shift (cellAt m (partner A)) σ) := by
  have h : σ ∘ axisReflection 2 (2*(A*(2*m+1) : ℕ)) = StatisticalMechanics.shift (cellAt m (partner A)) σ ∘ axisReflection 2 0 := by
    funext x
    refine congrArg σ (funext fun j => ?_)
    rw [Pi.add_apply,cellAt_apply]
    by_cases hj : j = 2
    · subst hj
      simp only [axisReflection,Function.update_self,partner,Pi.single_eq_same]
      push_cast
      ring
    · simp only [axisReflection,Function.update_of_ne hj,partner,Pi.single_eq_of_ne hj]
      ring
  rw [h]
  simp only [kept,near_reflect,level_reflect]

theorem kept_far (hν : IsFreeBoundaryState betaChi ν) (hs : Sealed ν) (hk : 1 ≤ k) (hL : 512 ≤ L) : ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 2*(L+257) ≤ n →
    ∀ ε : ℝ, 0 < ε → ∃ T : ℝ, 0 < T ∧ ∀ᶠ m : ℕ in atTop, ∀ D : ℝ, T ≤ D →
      (∫ σ, |level ν m σ|^k ∂(freeCube (32*(2*m+1))).toMeasure) ≤ D^k → ∀ δ : ℝ, |δ| = 1 → ∀ R : ℕ, 2*(n*(2*m+1)) ≤ R → ∀ a ∈ box R,
        (∫ σ, kept ν m L k (T*D) ε δ (StatisticalMechanics.shift a σ) ∂(freeCube R).toMeasure) ≤ C * (((n:ℝ)^k)⁻¹ * D^k) := by
  obtain ⟨C₁,hC₁,hwall⟩ := wall_cube
  obtain ⟨C₂,hC₂,hcube⟩ := product_cube
  obtain ⟨C₃,hC₃,ht⟩ := transfers hν Current.bounded_twist (Nat.cast_nonneg k)
  let A := L+257
  have hA₀ : (0:ℝ) < A := Nat.cast_pos.mpr (by omega)
  refine ⟨C₁*(C₃*((A:ℝ)^k*C₂+1)),by positivity,fun n hn ε hε => ?_⟩
  have hn₀ : (0:ℝ) < n := Nat.cast_pos.mpr (by omega)
  obtain ⟨T,hT,htw⟩ := twice hν hs hk hL (A := A) le_rfl hε (η := (((n:ℝ)^k)⁻¹)^2) (by positivity)
  refine ⟨T,hT,?_⟩
  have hsc : Tendsto (fun m : ℕ => A*(2*m+1)) atTop atTop := tendsto_atTop_mono (fun m => by
    calc
      m ≤ 1*(2*m+1) := by omega
      _ ≤ _ := Nat.mul_le_mul_right _ (by omega)) tendsto_id
  filter_upwards [htw,hsc.eventually ht] with m htw ht D hD hd δ hδ R hR a ha
  have hD₀ : 0 < D := hT.trans_le hD
  let s := 2*m+1
  let Y := kept ν m L k (T*D) ε δ
  have hY : Local (A*s) Y := (kept_local ν m L k (T*D) ε δ).mono (Nat.mul_le_mul_right _ (by omega))
  have hbox : InBox ν (A*s) Y := ⟨hY.bounded.1,by
    obtain ⟨B,hB⟩ := hY.bounded.2
    exact MemLp.of_bound hY.bounded.1.aestronglyMeasurable B (.of_forall hB),hY.reads⟩
  let q := ((n:ℝ)^k)⁻¹*D^k
  have hq : 0 ≤ q := by positivity
  have hm₀ : mirror ν Y (A*s) ≤ q := by
    refine Real.sqrt_le_iff.mpr ⟨hq,?_⟩
    have h := htw D hD hd δ hδ
    have he : (∫ σ, Y σ * Y (σ ∘ axisReflection 2 (2*(A*s : ℕ))) ∂ν.toMeasure) = ∫ σ, twin ν m L k A (T*D) ε δ σ ∂ν.toMeasure :=
      integral_congr_ae (.of_forall fun σ => congrArg (Y σ * ·) (kept_mirror A σ))
    refine he.trans_le (h.trans_eq ?_)
    rw [← mul_pow]
  have hp : prediction Y (A*s) ≤ C₂*D^k := by
    have hr : 0 < A*s := Nat.mul_pos (by omega) (by omega)
    refine (prediction_le_integral hr hY.bounded.1 (local_integrable hY _)).trans ?_
    have h := hcube (A*s) 1 (32*s) (by omega) (by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (by omega)) (fun _ => cellAt m 0)
      (fun i j hij => absurd (Subsingleton.elim i j) hij)
      (fun _ => mem_box_iff.mpr fun j => by rw [cellAt_apply,Pi.zero_apply,mul_zero]; constructor <;> omega)
      (fun _ => fun σ => |level ν m σ|^k) (fun _ => level_power ν m k)
    simp only [Fin.prod_univ_one,pow_one] at h
    have hz (σ : Ω) : level ν m (StatisticalMechanics.shift (cellAt m 0) σ) = level ν m σ := item_zero ν m σ
    have habs (σ : Ω) : |(|level ν m σ|^k)| = |level ν m σ|^k := abs_of_nonneg (by positivity)
    simp only [hz,habs] at h
    have hi := local_integrable (level_power ν m k) (freeCube (A*s))
    refine (integral_mono (local_integrable hY _).abs hi fun σ => ?_).trans (h.trans (mul_le_mul_of_nonneg_left hd hC₂.le))
    exact (abs_of_nonneg (kept_nonneg σ)).trans_le (kept_le σ)
  let l := n*s
  have hl : 2*(A*s) ≤ l := by
    change 2*(A*s) ≤ n*s
    rw [← mul_assoc]
    exact Nat.mul_le_mul_right _ hn
  have hs₀ : (0:ℝ) < s := Nat.cast_pos.mpr (by omega)
  have hl₀ : (0:ℝ) < (l:ℝ)^k := by
    have : (0:ℝ) < l := by simp only [l]; push_cast; exact mul_pos hn₀ (by exact_mod_cast hs₀)
    positivity
  have hb := ht l hl Y hY.bounded hY.reads ((l:ℝ)^k*q) (by positivity) fun h h₁ h₂ => by
    rw [Real.rpow_natCast]
    refine mul_le_mul (pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast h₂) k) ?_ (mirror_nonneg ..) hl₀.le
    exact (mirror_antitone hν hbox le_rfl ((Nat.le_mul_of_pos_left _ two_pos).trans h₁)).trans hm₀
  rw [Real.rpow_natCast,Real.rpow_natCast] at hb
  have hw : prediction Y l ≤ C₃*((A:ℝ)^k*C₂+1)*q := by
    have h₁ : ((A*s : ℕ):ℝ)^k*prediction Y (A*s) ≤ ((A*s : ℕ):ℝ)^k*(C₂*D^k) := mul_le_mul_of_nonneg_left hp (by positivity)
    have h₂ : ((A*s : ℕ):ℝ)^k*(C₂*D^k) = (l:ℝ)^k*((A:ℝ)^k*C₂*q) := by
      simp only [l,q]
      push_cast
      rw [mul_pow,mul_pow]
      field_simp
    have h₃ : (l:ℝ)^k*prediction Y l ≤ (l:ℝ)^k*(C₃*((A:ℝ)^k*C₂+1)*q) := by
      refine hb.trans ((mul_le_mul_of_nonneg_left (add_le_add (h₁.trans_eq h₂) le_rfl) hC₃.le).trans_eq ?_)
      ring
    exact le_of_mul_le_mul_left h₃ hl₀
  have hAl : A*s ≤ l := (Nat.le_mul_of_pos_left _ two_pos).trans hl
  have hl₂ : 2 ≤ l := (show 2 ≤ A*s from Nat.le_trans (show 2 ≤ A*1 by omega) (Nat.mul_le_mul_left A (by omega))).trans hAl
  have hYl : Local l Y := hY.mono hAl
  refine (hwall R l hl₂ hR a ha Y hYl).trans ((mul_le_mul_of_nonneg_left hw hC₁.le).trans_eq ?_)
  ring

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Pinned
