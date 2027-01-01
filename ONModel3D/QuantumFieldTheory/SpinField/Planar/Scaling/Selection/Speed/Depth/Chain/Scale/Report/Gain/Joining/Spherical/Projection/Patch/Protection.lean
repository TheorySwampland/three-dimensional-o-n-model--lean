module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Location
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Network.Flow.Slot.Arm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! The plain magnetic units may be chosen once on the phase lattice,
small enough for the spherical guard in every placement. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection

open Filter Finset Real
open scoped Topology Classical

open Network Network.Flow
open Mixed (Graph)
open Letter.Period.Magnetic (N)

namespace Registration

variable {κ : Type} {F : Frame κ} {I J : Type} {n b : ℕ}
    {L D A p B s H r σ : ℝ}


open Critical (Spacing)
open Atlas (Space)
open QFTInfra.Foundation (Point radius)

namespace Patch

variable {v w : Space} {a : Spacing} {g : Graph}

open Arm (Anchor)
variable {M : Model F} {K C δ : ℝ} {t ρ : Spacing} {d : Flow.Pattern}


structure Tiny (M : Model F) (t : Spacing) : Prop where
  lattice : ∃ j : ℤ, t.val = F.period^j
  clear : 5*(M.guard*t.val) ≤ F.protect*F.ends.unit.val
  small : M.guard*t.val ≤ 1/12

theorem tiny (M : Model F) (h : Fit F) : ∃ t, Tiny M t := by
  have hp := inv_pos.mpr F.period_pos
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one hp.le (inv_lt_one_of_one_lt₀ F.period_gt)
  have ht := hz.const_mul M.guard
  rw [mul_zero] at ht
  obtain ⟨n,hn,he⟩ := ((ht.eventually_le_const (by norm_num : (0:ℝ) < 1/12)).and
    (ht.eventually_le_const (div_pos (mul_pos h.pos F.ends.unit.property)
      (show (0:ℝ) < 5 by norm_num)))).exists
  refine ⟨⟨_,pow_pos hp n⟩,⟨-(n:ℤ),?_⟩,?_,hn⟩
  · change (F.period⁻¹)^n = _
    rw [zpow_neg,zpow_natCast,inv_pow]
  change 5*(M.guard*(F.period⁻¹)^n) ≤ _
  linarith only [he]

theorem tuned (h : Anchor w) (ht : Tiny M t) (hr : ∃ j : ℤ, ρ.val = F.period^j) :
    F.Tuned (image h ρ t d).word := by
  obtain ⟨j,hj⟩ := ht.lattice
  obtain ⟨k,hk⟩ := hr
  intro i
  refine Slot.tuned_of_power F (p := j+k) ?_
  change t.val*ρ.val = _
  rw [hj,hk,zpow_add₀ F.period_pos.ne']

theorem separate (h : Anchor w) (ht : Tiny M t)
    (hs : ρ.val ≤ 1/4) (hd : ∀ i, radius (d.point i) ≤ 4)
    (hc : d.Clear F.protect F.ends.unit) :
    (image h ρ t d).Protected M.guard F.ratio.val := by
  intro i j hij
  change Fin d.size at i j
  left
  change M.guard * (Atlas.unit (item h ρ (d.point i)) * (t.val*ρ.val)) +
    M.guard * (Atlas.unit (item h ρ (d.point j)) * (t.val*ρ.val)) <
    dist (Atlas.chart h.pole (item h ρ (d.point i))) (Atlas.chart h.pole (item h ρ (d.point j)))
  have hv (x : Point 2) : M.guard*(Atlas.unit x*(t.val*ρ.val)) ≤ M.guard*t.val*ρ.val :=
    (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (mul_pos t.property ρ.property).le (Atlas.unit_le x))
      (zero_le_one.trans M.guard_pos)).trans_eq (mul_assoc _ _ _).symm
  refine lt_of_lt_of_le ?_ (rate h hs (hd i) (hd j))
  linarith only [mul_lt_mul_of_pos_left (hc i j hij) ρ.property,
    mul_le_mul_of_nonneg_right ht.clear ρ.property.le,hv (item h ρ (d.point i)),hv (item h ρ (d.point j))]

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
