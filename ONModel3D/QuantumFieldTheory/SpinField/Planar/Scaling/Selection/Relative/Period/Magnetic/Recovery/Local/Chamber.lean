module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Recovery.Local.Margin
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Cylinder.Layout
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Choose one common rescaling for the occupied cells and a
single varying observation cell, including its boundary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local

open MeasureTheory Network Network.Flow Module
open UniqueCFT.Rigidity.Arc (Jet)
open QFTInfra.Foundation (Point)
open Critical (Spacing)
open Placement (Layout)
open Flow.Slot (Mass)
open scoped Topology Classical

variable {κ A : Type} {F : Network.Flow.Frame κ} {u q v s : ℝ} {k n : ℕ}
    {L : Layout F u u k} {S : Set (Point 2)} {a : Spacing}


open Stress.Fixed.Construction.Mesh.Root (embed)
open Cylinder (extent separated norm_le_extent extent_nonneg)

variable {D : Finset Site} {i : Site}

def span (D : Finset Site) (i : Site) := extent D + ‖embed i‖ + 2

theorem span_positive (D : Finset Site) (i : Site) : 0 < span D i := by
  unfold span
  have := extent_nonneg D
  positivity

structure Chamber (F : Network.Flow.Frame κ) (u : ℝ) (D : Finset Site) (i : Site) where
  zoom : Spacing
  small : zoom.val ≤ 1
  period : ∃ p : ℤ, zoom.val = F.period^p
  fit : zoom.val * span D i ≤ u

def chamber (F : Network.Flow.Frame κ) (hu : 0 < u) (D : Finset Site) (i : Site) :
    Chamber F u D i := by
  let h := exists_pow_lt_of_lt_one (div_pos hu (span_positive D i))
    (inv_lt_one_of_one_lt₀ F.period_gt)
  refine ⟨⟨_,inv_pos.mpr (pow_pos F.period_pos h.choose)⟩,
    inv_le_one_of_one_le₀ (one_le_pow₀ F.period_gt.le),⟨-(h.choose:ℤ),?_⟩,?_⟩
  · rw [zpow_neg,zpow_natCast]
  have hh := (lt_div_iff₀ (span_positive D i)).mp h.choose_spec
  rw [inv_pow] at hh
  exact hh.le

namespace Chamber

variable (B : Chamber F u D i)

def site (D : Finset Site) (j : Fin D.card) := embed (D.equivFin.symm j).val

def layout (hu : u < 1/2) : Layout F u u D.card where
  center j := B.zoom.val • site D j
  scale _ := B.zoom
  period _ := B.period
  small _ := B.small
  inside j := by
    rw [norm_smul_of_nonneg B.zoom.property.le,← mul_add]
    refine le_trans (mul_le_mul_of_nonneg_left ?_ B.zoom.property.le) B.fit
    unfold span site
    linarith only [norm_le_extent D (D.equivFin.symm j),hu,norm_nonneg (embed i)]
  apart j l hjl := by
    have he : (D.equivFin.symm j).val ≠ (D.equivFin.symm l).val :=
      fun h => hjl (D.equivFin.symm.injective (Subtype.ext h))
    rw [← smul_sub,norm_smul_of_nonneg B.zoom.property.le,← mul_add]
    exact mul_le_mul_of_nonneg_left ((show u+u ≤ 1 by linarith).trans (separated he))
      B.zoom.property.le

end Chamber

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Recovery.Local
end
