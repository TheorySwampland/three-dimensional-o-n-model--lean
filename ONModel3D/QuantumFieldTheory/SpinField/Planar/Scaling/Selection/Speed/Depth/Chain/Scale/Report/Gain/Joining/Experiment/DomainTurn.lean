module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment.Domain

/-! The origin is fixed by each signed coordinate permutation. Hence rotating an exterior index preserves its gap from the central patch. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment


open Critical Filter MeasureTheory Reference
open Spherical.Atlas (Resolution number origin embed turn)
open Recovery.Letter.Restart.Symmetry (Group3 point point_linear)
open Translation.Placement (Beyond)
open scoped Classical Topology

namespace Domain

variable {n N : ℕ} {R : Resolution} {d : Spacing}
    {i j : Fin (R.count n)}

def moved (g : Group3) (i : Fin (R.count n)) :=
  (number (R.width n)).symm (Spherical.Atlas.Cell.turn g.1 (number _ i))

theorem address (g : Group3) (i : Fin (R.count n)) :
    number (R.width n) (moved g i) = Spherical.Atlas.Cell.turn g.1 (number _ i) :=
  Equiv.apply_symm_apply _ _

theorem fixed_origin (g : Group3) : turn g.1 (embed origin) = embed origin := by
  have h : point g.1 0 = 0 := map_zero (point_linear g.1)
  rw [embed,sub_self,← Spherical.Atlas.turn_chart, Spherical.Atlas.turn_north,h]

theorem beyond (g : Group3) (h : Beyond R n N i d origin) :
    Beyond R n N (moved g i) d origin := by
  have hh : R.center n (moved g i) = turn g.1 (R.center n i) := by
    change (number (R.width n) (moved g i)).center = _
    rw [address,Spherical.Atlas.Cell.center_turn]
    rfl
  change _ ≤ dist (R.center n (moved g i)) (embed origin)
  rw [hh,← fixed_origin g,(turn g.1).isometry.dist_eq]
  exact h

theorem injective (R : Resolution) (n N : ℕ) (d : Spacing) :
    Set.InjOn (index R n N) (↑(zone R n N d \ box N) : Set Site) := by
  intro i hi j hj he
  have h₁ := Finset.mem_sdiff.mp hi
  have h₂ := Finset.mem_sdiff.mp hj
  rw [← (decode h₁.1 h₁.2).1,he]
  exact (decode h₂.1 h₂.2).1

end Domain
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Experiment
end
