module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Slot.Layout
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Height.Window
import Mathlib.Tactic.Linarith

/-! A common power of the period places an arbitrary finite set of
lattice cells in one local cube. Its reciprocal is bounded linearly
in the radius of the set. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder

open Network.Flow (Frame Wide)
open Stress.Fixed.Construction.Mesh.Root (embed)
open Stress.Fixed.Construction.Mesh.Height (embed_norm)
open Critical (Spacing)
open Finset

variable {κ : Type} {F : Frame κ} {u R : ℝ}

theorem separated {x y : Site} (h : x ≠ y) : 1 ≤ ‖embed x - embed y‖ := by
  rw [← map_sub,embed_norm]
  obtain ⟨i,hi⟩ := Function.ne_iff.mp (sub_ne_zero.mpr h)
  have h1 : 1 ≤ ((x-y) i).natAbs := Int.natAbs_pos.mpr hi
  refine le_trans ?_ (norm_le_pi_norm (x-y) i)
  rw [Int.norm_eq_abs,← Int.cast_abs,Int.abs_eq_natAbs,Int.cast_natCast]
  exact_mod_cast h1

variable (s : Finset Site)

def extent := (insert (0:ℝ) (s.image (fun i => ‖i‖))).max' (insert_nonempty _ _)

theorem extent_nonneg : 0 ≤ extent s := le_max' _ _ (mem_insert_self _ _)

theorem extent_le (hR : 0 ≤ R) (hs : ∀ x ∈ s, ‖x‖ ≤ R) : extent s ≤ R :=
  max'_le _ _ _ fun t ht => by
    rcases mem_insert.mp ht with rfl|ht
    · exact hR
    obtain ⟨x,hx,rfl⟩ := mem_image.mp ht
    exact hs _ hx

theorem norm_le_extent (x : s) : ‖embed x.val‖ ≤ extent s := by
  rw [embed_norm]
  exact le_max' _ _ (mem_insert_of_mem (mem_image_of_mem _ x.property))

theorem fit (F : Frame κ) (hp : 0 < u) :
    ∃ a : Spacing, (∃ l : ℤ, a.val = F.period^l) ∧ a.val ≤ 1 ∧
      a.val*(extent s+u) ≤ u ∧ a.val⁻¹ ≤ F.period*((extent s+u)/u) := by
  have h := (one_le_div hp).mpr (le_add_of_nonneg_left (extent_nonneg s))
  obtain ⟨n,hn,hm⟩ := exists_nat_pow_near h F.period_gt
  have hb := F.period_gt
  have hv := pow_pos F.period_pos (n+1)
  refine ⟨⟨(F.period^(n+1))⁻¹,inv_pos.mpr hv⟩,⟨-↑(n+1),?_⟩,?_,?_,?_⟩
  · rw [zpow_neg,zpow_natCast]
  · exact inv_le_one_of_one_le₀ (one_le_pow₀ hb.le)
  · exact (inv_mul_le_iff₀ hv).mpr ((div_lt_iff₀ hp).mp hm).le
  change ((F.period^(n+1))⁻¹)⁻¹ ≤ _
  rw [inv_inv,pow_succ']
  exact mul_le_mul_of_nonneg_left hn F.period_pos.le

variable (F) (hp : 0 < u) (hu : u < 1/2)

def unit := (fit s F hp).choose

theorem unit_inverse : (unit F s hp).val⁻¹ ≤ F.period*((extent s+u)/u) :=
  (fit s F hp).choose_spec.2.2.2

def layout : Placement.Layout F u u s.card where
  center i := (unit F s hp).val • embed (s.equivFin.symm i).val
  scale _ := unit F s hp
  small _ := (fit s F hp).choose_spec.2.1
  period _ := (fit s F hp).choose_spec.1
  inside i := by
    rw [norm_smul,Real.norm_of_nonneg (unit F s hp).property.le,← mul_add]
    exact (mul_le_mul_of_nonneg_left
      (add_le_add (norm_le_extent _ _) le_rfl) (unit F s hp).property.le).trans
        (fit s F hp).choose_spec.2.2.1
  apart i j hij := by
    have hne : (s.equivFin.symm i).val ≠ (s.equivFin.symm j).val :=
      fun e => hij (s.equivFin.symm.injective (Subtype.ext e))
    rw [← smul_sub,norm_smul,Real.norm_of_nonneg (unit F s hp).property.le,← mul_add]
    exact mul_le_mul_of_nonneg_left ((show u+u ≤ 1 by linarith).trans (separated hne))
      (unit F s hp).property.le

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Cylinder
end
