module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Positive.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Zero.Result
public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Wire.Definition
import ONModel3D.StatisticalMechanics.PhaseDiagram.Surface
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-! A common periodic input before the wall is inserted.
The field can vanish at any temperature of finite susceptibility. The inner point
is separated from the entire wall by the same distance, so the bound is uniform
in its location, in the radius and in the choice of the empty axis. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall

open Filter PhaseDiagram.Threshold PhaseDiagram.Decay.Radial
open FixedCenter.Large.Response (tilt)
open LeeYang (Admits)
open Wire (pair wall)
open scoped Topology

variable {N : ℕ+} {a j : Fin N} {β h : ℝ} {n r : ℕ}

theorem admissible (hβ : 0 < β) (h : ℝ) (haj : a ≠ j) (L : Side) :
    Admits a (tilt β (project L) j h) := by
  rw [Kernel.tilt_eq_act,Stiffness.Slab.act_eq]
  exact ExternalField.Decay.admits_graphAction _ _ (fun _ => hβ.le)
    (Stiffness.Slab.profile_free haj.symm) (fun _ _ => le_rfl) (fun _ => rfl)

theorem card_image (hn : 2 ≤ n) (hr : r ≤ n ^ 8) (L : Side) :
    ((wall r).image (project L)).card ≤ n ^ 30 := by
  have h1 : 1 ≤ n ^ 8 := one_le_pow₀ (by omega)
  have h2 : 3 ≤ n ^ 2 := (by decide : 3 ≤ (2 : ℕ) ^ 2).trans (Nat.pow_le_pow_left hn _)
  refine Finset.card_image_le.trans ((Finset.card_le_card (Finset.filter_subset _ _)).trans ?_)
  rw [PhaseDiagram.Pressure.box_card,show (30 : ℕ) = 10 * 3 from rfl,pow_mul]
  apply Nat.pow_le_pow_left
  calc
    2 * r + 1 ≤ 3 * n ^ 8 := by omega
    _ ≤ n ^ 2 * n ^ 8 := Nat.mul_le_mul_right _ h2
    _ = n ^ 10 := (pow_add n 2 8).symm

theorem distance {x y : Site} (hx : rad x + n ≤ r) (hy : y ∈ wall r) :
    n ≤ rad (x - y) := by
  have h1 := (Finset.mem_filter.mp hy).2
  have h2 := rad_add_le (y-x) x
  rw [sub_add_cancel,← neg_sub x y,rad_neg] at h2
  omega

private theorem power_of_exp {c C : ℝ} (hc : 0 < c) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, C * Real.exp (-(c * (n : ℝ))) ≤ 1 / (n : ℝ) ^ M := by
  have ht := ((tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (M : ℝ) c hc).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))).const_mul C
  rw [mul_zero] at ht
  filter_upwards [eventually_gt_atTop 0,ht.eventually_le_const zero_lt_one] with n hn h
  rw [le_div_iff₀ (by positivity)]
  simp only [Function.comp_apply,Real.rpow_natCast,neg_mul] at h
  rwa [mul_assoc,mul_comm (Real.exp _)]

private theorem uniform (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h)
    (hs : h = 0 → β ∉ divergenceSet N) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ r : ℕ, ∀ᶠ L : Side in atTop,
      Set.InjOn (project L) (box (r+2) : Set Site) ∧
      ∀ a j : Fin N, a ≠ j → ∀ x ∈ box r, ∀ y ∈ box r,
        pair (tilt β (project L) j h) a (project L x) (project L y) ≤
          C * Real.exp (-(c * (rad (x-y) : ℝ))) := by
  rcases hh.eq_or_lt with he|hp
  · subst h
    obtain ⟨c,C,hc,hC,hL⟩ := Zero.decay hN hβ (hs rfl)
    exact ⟨c,C,hc,hC,fun r => (hL r).mono fun _ hl => ⟨hl.1,fun a j _ => hl.2 a j⟩⟩
  · obtain ⟨c,C,hc,hC,hL⟩ := Positive.uniform N hβ hp
    exact ⟨c,C,hc,hC,fun r => (hL r).mono fun _ hl => ⟨hl.1,fun a j => hl.2 j a⟩⟩

/-- The complete wall image in the unperturbed reference meets any imposed polynomial test. -/
theorem input (hN : 2 ≤ N.val) (hβ : 0 < β) (hh : 0 ≤ h)
    (hs : h = 0 → β ∉ divergenceSet N) (M : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ r : ℕ, ∀ᶠ L : Side in atTop,
      Set.InjOn (project L) (box (r+2) : Set Site) ∧
      ∀ a j : Fin N, a ≠ j → ∀ x ∈ box r, rad x + n ≤ r →
        ∀ i ∈ (wall r).image (project L),
          pair (tilt β (project L) j h) a (project L x) i ≤ 1 / (n : ℝ) ^ M := by
  obtain ⟨c,C,hc,hC,hL⟩ := uniform hN hβ hh hs
  filter_upwards [power_of_exp (C := C) hc M] with n hn r
  filter_upwards [hL r] with L hl
  refine ⟨hl.1,fun a j haj x hx hd i hi => ?_⟩
  obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hi
  refine (hl.2 a j haj x hx y (Finset.mem_filter.mp hy).1).trans (le_trans ?_ hn)
  exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (distance hd hy)) hc.le))) hC.le

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Reference.Wall
