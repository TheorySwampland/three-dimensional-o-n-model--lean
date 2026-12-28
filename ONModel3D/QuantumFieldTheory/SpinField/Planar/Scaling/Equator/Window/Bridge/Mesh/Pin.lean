module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Pin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Size
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Geometry.Mean
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Temporarily count also the pinned sites of the belt. This does
not alter the cell count on an avoiding path. Only the narrow outer
neighborhood of the pins has to be charged to the sparse time estimate. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh

open Finset Filter
open Ramp (Gap)
open Ramp.Budget.Geometry (core belt padding pinned_volume)
open Stress.Fixed.Construction.Displacement.Report.Layer (rect)

variable {D J V Λ : Finset Site} {c : Site} {R i w r : ℕ} {N β σ : ℝ}

theorem visited_pin (g : Gap c R D) (u : List ↥Λ) (h : ∀ x ∈ u, x.val ∉ J) :
    Ramp.Budget.Geometry.visited r (V ∪ (belt g ∩ J)) u =
      Ramp.Budget.Geometry.visited r V u := by
  unfold Ramp.Budget.Geometry.visited
  refine congrArg (Finset.image _) (filter_congr fun x hx => ?_)
  simp only [mem_union,mem_inter,h x (List.mem_toFinset.mp hx),and_false,or_false]

theorem pin_split (g : Gap c R D) (J V : Finset Site) (w : ℕ) :
    (belt g \ (V ∪ (belt g ∩ J))).card ≤
      (core g J w \ V).card + ((belt g \ core g J w) \ J).card := by
  refine le_trans (card_le_card ?_) (card_union_le _ _)
  intro x hx
  obtain ⟨hx,h⟩ := mem_sdiff.mp hx
  by_cases hc : x ∈ core g J w
  · exact mem_union_left _ (mem_sdiff.mpr ⟨hc,fun hv => h (mem_union_left _ hv)⟩)
  exact mem_union_right _ (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hx,hc⟩,
    fun hj => h (mem_union_right _ (mem_inter.mpr ⟨hx,hj⟩))⟩)

theorem pad_bound (hn : 1 ≤ N) (hb : 3*β ≤ 1) (hr : N ≤ (R:ℝ)) :
    1 ≤ padding R N β ∧ (padding R N β : ℝ) ≤ 2 * ((R:ℝ) * N^(-(3*β))) := by
  have hp := zero_lt_one.trans_le hn
  have hu : 1 ≤ (R:ℝ) * N^(-(3*β)) := by
    rw [Real.rpow_neg hp.le,← div_eq_mul_inv,one_le_div (by positivity)]
    exact (Real.rpow_le_self_of_one_le hn hb).trans hr
  exact ⟨Nat.ceil_pos.mpr (zero_lt_one.trans_le hu),
    (Nat.ceil_lt_add_one (zero_le_one.trans hu)).le.trans (by linarith only [hu])⟩

theorem pin_volume (hβ : 0 < β) (hβ' : 3*β ≤ 1) (hσ : 0 < σ) (l : ℕ) :
    ∀ᶠ N : ℝ in atTop, ∀ {c : Site} {R : ℕ} {D V : Finset Site} (g : Gap c R D)
      (T : Finset (Site × Site)), T.card ≤ l → N ≤ (R:ℝ) →
      ((core g (T.biUnion rect) (padding R N β) \ V).card:ℝ) ≤ (R:ℝ)^3 * N^(-σ) →
      ((belt g \ (V ∪ (belt g ∩ T.biUnion rect))).card:ℝ) ≤
        (R:ℝ)^3 * N^(-min β (σ/2)) := by
  let δ := min β (σ/2)
  have hd : 0 < δ := lt_min hβ (half_pos hσ)
  filter_upwards [eventually_ge_atTop (1:ℝ),
    (tendsto_rpow_atTop hd).eventually_ge_atTop (1 + 60000 * (l:ℝ))] with N hn h
  intro c R D V g T ht hr hv
  have hp := zero_lt_one.trans_le hn
  have hR := Nat.one_le_cast.mp (hn.trans hr)
  obtain ⟨hw,hw'⟩ := pad_bound hn hβ' hr
  have hu := pinned_volume g T hR hw
  have h₁ := Real.rpow_le_rpow_of_exponent_le hn
    (by linarith only [show δ ≤ σ/2 from min_le_right ..] : -σ ≤ -(2*δ))
  have h₂ := Real.rpow_le_rpow_of_exponent_le hn
    (by linarith only [show δ ≤ β from min_le_left ..,hβ] : -(3*β) ≤ -(2*δ))
  have hx : ((belt g \ core g (T.biUnion rect) (padding R N β)) \ T.biUnion rect).card ≤
      60000 * (l:ℝ) * ((R:ℝ)^3 * N^(-(2*δ))) := by
    have hy := hw'.trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left h₂ (Nat.cast_nonneg R)) (by norm_num))
    refine hu.trans ((mul_le_mul
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr ht)
        (by norm_num : (0:ℝ) ≤ 30000)) (sq_nonneg _)) hy (Nat.cast_nonneg _) (by positivity)).trans_eq ?_)
    ring
  refine (Nat.cast_le.mpr (pin_split g _ _ (padding R N β))).trans ?_
  rw [Nat.cast_add]
  refine (add_le_add (hv.trans (mul_le_mul_of_nonneg_left h₁ (by positivity))) hx).trans ?_
  calc
    _ = (1 + 60000 * (l:ℝ)) * ((R:ℝ)^3 * N^(-(2*δ))) := by ring
    _ ≤ N^δ * ((R:ℝ)^3 * N^(-(2*δ))) := mul_le_mul_of_nonneg_right h (by positivity)
    _ = _ := by rw [mul_left_comm,← Real.rpow_add hp,show δ + -(2*δ) = -δ by ring]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Bridge.Mesh
