module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Visit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Layer.Match.Sphere.Pair
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Ring.Profile
import Mathlib.Tactic.Linarith

/-! A fixed translation and dilation place the closed unit cell
inside the punctured unit ball. This same change of variables
works simultaneously for every mark and every depth. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere

open Critical QFTInfra.Foundation
open Stress.Multiple.Expansion.Window (placeTest_support width)
open Stress (ConformalLaw)
open Scaling.Collision.Ring (radius_le_two_norm)
open Row (pair)

def corner : Point 2 := 1

def quarter : Spacing := ⟨1/4,by norm_num⟩

theorem norm_corner : ‖corner‖ = 1 := norm_one

namespace Row

def anchor (X : Row) (Δ : ℝ) := (X.translate Δ corner).shrink Δ quarter

def restore (X : Row) (Δ : ℝ) := (X.shrink Δ (rev quarter)).translate Δ (-corner)

variable {μ : FieldLaw 2} {Δ : ℝ} {X Y : Row}

theorem compact.anchor (hx : X.compact) (Δ : ℝ) : (X.anchor Δ).compact :=
  (hx.move Δ unit corner).move Δ quarter 0

theorem compact.restore (hx : X.compact) (Δ : ℝ) : (X.restore Δ).compact :=
  (hx.move Δ (rev quarter) 0).move Δ unit (-corner)

theorem localCell.norm (hx : X.localCell) (i : X.index)
    {x : Point 2} (h : x ∈ tsupport ⇑(X.test i)) : ‖x‖ ≤ 1/2 := by
  have hh : Function.support ⇑(X.test i) ⊆ {z | ‖z‖ ≤ 1/2} :=
    fun z hz => le_of_not_gt fun ht => hz (hx.2 i z ht)
  exact closure_minimal hh (isClosed_le continuous_norm continuous_const) h

theorem localCell.region (hx : X.localCell) (Δ : ℝ) (i : X.index)
    {x : Point 2} (h : x ∈ tsupport ⇑((X.anchor Δ).test i)) :
    1/8 ≤ ‖x‖ ∧ ‖x‖ ≤ 3/8 := by
  obtain ⟨y,hy,rfl⟩ := scale_support Δ quarter (hx.1.move Δ unit corner i) h
  obtain ⟨z,hz,he⟩ := placeTest_support Δ unit corner (hx.1 i) hy
  change (1:ℝ) • z + corner = y at he
  rw [one_smul] at he
  rw [← he,norm_smul,Real.norm_of_nonneg quarter.property.le]
  have ht := norm_sub_le (z + corner) z
  rw [add_sub_cancel_left] at ht
  have hq : quarter.val = 1/4 := rfl
  constructor <;> linarith only [norm_add_le z corner,hx.norm i hz,norm_corner,ht,
    congrArg (· * ‖z + corner‖) hq]

theorem localCell.inside (hx : X.localCell) (Δ : ℝ) : (X.anchor Δ).inside := by
  intro i
  refine ⟨⟨hx.1.anchor Δ i,fun h => ?_⟩,fun x h => ?_⟩
  · have hn := (hx.region Δ i h).1
    norm_num at hn
  linarith only [radius_le_two_norm x,(hx.region Δ i h).2]

theorem restore_anchor (X : Row) (Δ : ℝ) : (X.anchor Δ).restore Δ = X := by
  have hw : width (rev quarter) quarter = unit :=
    Subtype.ext (inv_mul_cancel₀ quarter.property.ne')
  rw [restore,anchor,shrink_shrink,hw,shrink_unit,translate_translate,
    add_neg_cancel,translate_zero]

theorem square.anchor (hs : X.square μ) (hc : ConformalLaw μ Δ) (hx : X.compact) :
    (X.anchor Δ).square μ :=
  (hs.move hc hx unit corner).move hc (hx.move Δ unit corner) quarter 0

theorem square.restore (hs : X.square μ) (hc : ConformalLaw μ Δ) (hx : X.compact) :
    (X.restore Δ).square μ :=
  (hs.move hc hx (rev quarter) 0).move hc (hx.move Δ (rev quarter) 0) unit (-corner)

theorem pair_anchor (hc : ConformalLaw μ Δ) (hx : X.compact) (hy : Y.compact) :
    pair μ (X.anchor Δ) (Y.anchor Δ) = pair μ X Y :=
  ((pair_move hc hx hy unit corner).trans
    (pair_move hc (hx.move Δ unit corner) (hy.move Δ unit corner) quarter 0)).symm

theorem pair_restore (hc : ConformalLaw μ Δ) (hx : X.compact) (hy : Y.compact) :
    pair μ (X.restore Δ) (Y.restore Δ) = pair μ X Y :=
  ((pair_move hc hx hy (rev quarter) 0).trans
    (pair_move hc (hx.move Δ (rev quarter) 0) (hy.move Δ (rev quarter) 0)
      unit (-corner))).symm

end Row
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Recovery.Layer.Match.Sphere
end
