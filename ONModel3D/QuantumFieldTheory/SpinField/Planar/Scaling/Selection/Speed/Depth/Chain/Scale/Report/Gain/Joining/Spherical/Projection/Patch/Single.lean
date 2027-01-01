module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection.Patch.Protection
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! Control every native occurrence of a plain template and register
the template on the selected cell with the required safety margin. -/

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


theorem size (h : Anchor w) (ht : Tiny M t) (B : ℝ)
    (ρ : Spacing) (d : Flow.Pattern) (i : Fin d.size) :
    M.guard*(image h ρ t d).finalScale B i ≤ ρ.val/12 := by
  rw [final]
  have he := mul_le_of_le_one_left (mul_pos t.property ρ.property).le
    (Atlas.unit_le (item h ρ (d.point i)))
  linarith only [mul_le_mul_of_nonneg_left he (zero_le_one.trans M.guard_pos),
    mul_le_mul_of_nonneg_right ht.small ρ.property.le]

theorem inside (h : Anchor w) (ht : Tiny M t)
    (hs : ρ.val ≤ 1/4) (hd : ∀ i, radius (d.point i) ≤ 4) :
    (image h ρ t d).Internal M.guard F.ratio.val := by
  intro i
  change Fin d.size at i
  have hh := near h hs (hd i)
  have hp := size h ht F.ratio.val ρ d i
  change M.guard*(image h ρ t d).finalScale F.ratio.val i ≤
    dist (Atlas.chart h.pole (item h ρ (d.point i))) (-h.pole)
  rw [Graph.chart_pole h.norm]
  refine hp.trans ?_
  have hk := Real.sqrt_nonneg (Atlas.unit (item h ρ (d.point i)))
  have he := Real.sq_sqrt (Atlas.unit_pos (item h ρ (d.point i))).le
  nlinarith only [hh,hk,he,hs]

variable {u : I → Space} {x : I}

theorem registered (h : Anchor (u x)) (ht : Tiny M t)
    (hr : ∃ j : ℤ, ρ.val = F.period^j) (hs : ρ.val ≤ 1/4)
    (hd : ∀ i, radius (d.point i) ≤ 4)
    (hc : d.Clear F.protect F.ends.unit)
    (hu : ∀ i, ρ.val * radius (d.point i) + ρ.val/12 ≤ M.radius*s) :
    M.Valid u s {x} (image h ρ t d) := by
  refine ⟨tuned h ht hr,separate h ht hs hd hc,inside h ht hs hd,?_,?_⟩
  · exact fun _ hi => (hi rfl).elim
  intro i
  change Fin d.size at i
  refine ⟨x,mem_singleton_self _,?_⟩
  exact (add_le_add (close h ρ (d.point i)) (size h ht _ ρ d i)).trans (hu i)

theorem inner (h : Anchor (u x)) (ht : Tiny M t)
    (hr : ∃ j : ℤ, ρ.val = F.period^j) (hs : ρ.val ≤ 1/4)
    (hd : ∀ i, radius (d.point i) ≤ 1/12)
    (hc : d.Clear F.protect F.ends.unit)
    (hu : ρ.val ≤ 4*M.radius*s) :
    M.Valid u s {x} (image h ρ t d) :=
  registered h ht hr hs (fun i => (hd i).trans (by norm_num)) hc fun i => by
    linarith only [mul_le_mul_of_nonneg_left (hd i) ρ.property.le,hu,
      show 0 < ρ.val from ρ.property]

end Patch


end Registration

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Projection
end
