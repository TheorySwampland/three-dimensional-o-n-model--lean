module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Distance
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap.Interpolation
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform second moment of the posterior covariance for every pair in the inner cube. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap

open StatisticalMechanics StatisticalMechanics.PhaseDiagram Finset
open StatisticalMechanics.PhaseDiagram.Decay.Radial (rad)
open NonGaussian (betaChi boxSum twoPoint)
open NonGaussian.Threshold (betaChi_pos)
open NonGaussian.Bridge (freeGraph response)
open NonGaussian.Bridge.Prediction (coord observedSites mem_observedSites)
open Thermal.Dose (arm)
open Window.Prediction (Profile)

variable {Λ S : Finset Site} {r s : ℕ} {x y c : Site} {C ν E : ℝ}
    {G : ℕ → ℝ} {I : Type} [Fintype I]

def singleCost (C ν E : ℝ) :=
  (4*C*C)^8 * (8*(1+((E*C^2)*C^2 / Profile.tolerance C ν)^2))^2 * (8*C)^8

theorem singleCost_nonneg (C ν E : ℝ) : 0 ≤ singleCost C ν E := by
  unfold singleCost
  positivity

theorem precision_cut (h : Profile G C ν) (hs : s ≤ r) (hE : 0 ≤ E) :
    E / (((r:ℝ)+1)^3 * G r^2) ≤ (E*C^2) / (((s:ℝ)+1)^3 * G s^2) := by
  have hs' := h.pos s
  have hr' := h.pos r
  rw [div_le_div_iff₀ (by positivity) (by positivity), mul_assoc E (C^2)]
  exact mul_le_mul_of_nonneg_left (h.growth hs) hE

/-- The additional pins may be anywhere in the complement of the
cut cube. The price applies to the full repeated-site table. -/
theorem estimate (h : Profile G C ν) (ha : ∀ t, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ I) (D : Finset ↥Λ) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) {a : ↥Λ} (hx : a.val ∉ S) (hi : a.val ∈ move c (box (7*r)))
    (hv : move c (box (20*r)) ⊆ Λ)
    (hD : ∀ z ∈ D, z.val ∉ move a.val (box (cut r S a.val y))) (i : Fin 2) :
    A.estimate (freeGraph betaChi_pos.le Λ) D (coord i a) 16 ≤
      (singleCost C ν E * G r^8 * edge r S a.val y ^ (8*ν))^2 := by
  refine A.estimate_bound _ _ (by decide : Even 16)
    (NonGaussian.Bridge.Prediction.coord_cont i a) (Channel.coord_bound i a) ?_
  intro ξ
  have hh := cut_le r S a.val y
  have hb : betaChi ∈ Set.Icc 0 betaChi := ⟨betaChi_pos.le,le_rfl⟩
  refine (Window.Prediction.at_precision hb h ha A D ξ
    (cut_support hr hi hv S y) hD hA (fun k => (he k).trans (precision_cut h hh hE)) i).trans ?_
  have hd := zero_lt_one.trans_le (edge_one r S a.val y)
  have hh' := profile_bound h hh hd (cut_ratio hr hx y)
  have hp := pow_le_pow_left₀ (h.pos _).le hh' 16
  refine (mul_le_mul_of_nonneg_left hp (by positivity)).trans_eq ?_
  rw [mul_pow (8*C*G r),mul_pow (singleCost C ν E * G r^8) (edge r S a.val y ^ (8*ν)),
    ← Real.rpow_mul_natCast hd.le,← Real.rpow_mul_natCast hd.le]
  unfold singleCost
  push_cast
  rw [show 8*ν*2 = ν*16 by ring]
  ring

theorem eighth (h : Profile G C ν) (ha : ∀ t, arm betaChi (box t) 0 ≤ G t)
    (A : Channel ↥Λ I) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (i j : Fin 2) (a b : ↥Λ) (hi : a.val ∈ move c (box (7*r)))
    (hj : b.val ∈ move c (box (7*r))) (hd : 2 ≤ rad (a.val-b.val))
    (hx : a.val ∉ S) (hy : b.val ∉ S) :
    A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ S) i j a b 8 ≤
      (256 * singleCost C ν E ^ 2) * (G r^2)^8 * product r S a.val b.val ^ (8*ν) := by
  let X := move a.val (box (cut r S a.val b.val))
  let Y := move b.val (box (cut r S b.val a.val))
  let D := outside Λ X Y
  have hxy := cut_apart hd r S
  have ht : observedSites Λ S ⊆ D :=
    outside_subset (cut_free hr hx _) (cut_free hr hy _)
  have hs : Split (freeGraph betaChi_pos.le Λ) D (observedSites Λ X) :=
    split_cubes _ Λ (fun _ hu _ hv => apart hxy hu hv)
  have huh : a ∈ observedSites Λ X := (mem_observedSites ..).mpr (center_mem ..)
  have hw' : b ∉ observedSites Λ X := fun h => by
    have hh' := apart hxy ((mem_observedSites ..).mp h) (center_mem ..)
    exact hh'.not_ge (by rw [dist_self]; exact zero_le_one)
  have hl := estimate h ha A D hA hE he hr hx hi hv
    (y := b.val) (fun _ hz => (mem_filter.mp hz).2.1) i
  have hu := estimate h ha A D hA hE he hr hy hj hv
    (y := a.val) (fun _ hz => (mem_filter.mp hz).2.2) j
  have hc := singleCost_nonneg C ν E
  have hk := zero_le_one.trans (edge_one r S a.val b.val)
  have hk' := zero_le_one.trans (edge_one r S b.val a.val)
  refine (A.two_roots _ _ ht hs huh hw' (by positivity) (by positivity) hl hu).trans_eq ?_
  rw [product,Real.mul_rpow hk hk']
  ring

theorem close_kernel (h : Profile G C ν) (hr : 1 ≤ r)
    (hd : rad (x-y) < 2) (S : Finset Site) :
    1 ≤ (8*C)^4 * (G r^2)^2 * kernel ν r S x y := by
  have hq := proximity_pos r x y
  have hk := zero_le_one.trans (edge_one r S x y)
  have hp : proximity r x y * proximity r x y ≤ product r S x y := by
    rw [product]
    refine mul_le_mul (le_max_right ..) ?_ hq.le hk
    rw [proximity_symm]
    exact le_max_right ..
  have ht := Real.rpow_le_rpow (mul_nonneg hq.le hq.le) hp
    (by linarith only [h.lower] : 0 ≤ 8*ν/7)
  have he := one_le_pow₀ (profile_near h hr hd) (n := 4)
  rw [kernel]
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ proximity r x y ^ (12*ν/7)))
    (by positivity : 0 ≤ (8*C)^4 * (G r^2)^2)))
  rw [mul_pow (8*C*G r),← Real.rpow_mul_natCast hq.le, Real.mul_rpow hq.le hq.le,
    ← Real.rpow_add hq,← Real.rpow_add hq]
  push_cast
  rw [show 12*ν/7 + (8*ν/7+8*ν/7) = ν*4 by ring]
  exact le_of_eq (by ring)

open MeasureTheory

theorem bounded (A : Channel ↥Λ I) (D : Finset ↥Λ) (i j : Fin 2) (a b : ↥Λ) :
    A.moment (freeGraph betaChi_pos.le Λ) D i j a b 2 ≤ 4 := by
  let g := freeGraph betaChi_pos.le Λ
  rw [A.moment_joint]
  have hz := norm_integral_le_of_norm_le_const (μ := (A.joint g D).toMeasure)
    (f := fun z => |A.cov g D z.1 z.2 i j a b|^2) (C := (2:ℝ)^2)
    (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_pow,abs_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (A.cov_bound ..) 2)
  rw [Real.norm_eq_abs,probReal_univ,mul_one] at hz
  exact (le_abs_self _).trans (hz.trans_eq (by norm_num))

def pairCost (C ν E : ℝ) := 4*(8*C)^4 + (ordinaryCost C + 256 * singleCost C ν E ^ 2)

theorem pairCost_pos (h : 1 ≤ C) (ν E : ℝ) : 0 < pairCost C ν E := by
  have hc := zero_lt_one.trans_le h
  have hv := ordinaryCost_nonneg C
  unfold pairCost
  positivity

theorem pair {μ : ProbabilityMeasure (SpinConfiguration 2)}
    (hμ : IsFreeBoundaryState betaChi μ) (h : Profile G C ν)
    (ha : ∀ t, arm betaChi (box t) 0 ≤ G t)
    (hg : ∀ t, boxSum μ t ≤ ((t:ℝ)+1)^3 * G t^2)
    (A : Channel ↥Λ I) (hA : ∀ k, 0 ≤ A.amp k)
    (hE : 0 ≤ E)
    (he : ∀ x : ↥Λ, ∑ k ∈ univ.filter (fun k => A.atSite k = x), A.amp k^2 ≤
      E / (((r:ℝ)+1)^3 * G r^2))
    (hr : 1 ≤ r) (hv : move c (box (20*r)) ⊆ Λ)
    (i j : Fin 2) (a b : ↥Λ) (hi : a.val ∈ move c (box (7*r)))
    (hj : b.val ∈ move c (box (7*r))) :
    A.moment (freeGraph betaChi_pos.le Λ) (observedSites Λ S) i j a b 2 ≤
      pairCost C ν E * (G r^2)^2 * kernel ν r S a.val b.val := by
  have hK := kernel_nonneg ν r S a.val b.val
  have hp := pairCost_pos h.one ν E
  by_cases hp' : a ∈ observedSites Λ S ∨ b ∈ observedSites Λ S
  · simp only [Channel.moment, A.cov_zero _ _ _ _ i j hp', abs_zero,
      zero_pow (by decide : 2 ≠ 0), integral_zero]
    positivity
  have hx : a.val ∉ S := fun h => hp' (.inl ((mem_observedSites Λ S a).mpr h))
  have hy : b.val ∉ S := fun h => hp' (.inr ((mem_observedSites Λ S b).mpr h))
  rw [pairCost,add_mul,add_mul]
  rcases lt_or_ge (rad (a.val-b.val)) 2 with hd|hd
  · have ho := ordinaryCost_nonneg C
    refine le_add_of_le_of_nonneg ?_ (by positivity)
    refine (bounded ..).trans ?_
    exact (le_mul_of_one_le_right (by norm_num : (0:ℝ) ≤ 4)
      (close_kernel h hr hd S)).trans_eq (by ring)
  exact le_add_of_nonneg_of_le (by positivity)
    (second A _ _ i j a b (sq_pos_of_pos (h.pos r)) (ordinary hμ h hg hr A _ i j a b hd)
      (eighth h ha A hA hE he hr hv i j a b hi hj hd hx hy))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Overlap
end
