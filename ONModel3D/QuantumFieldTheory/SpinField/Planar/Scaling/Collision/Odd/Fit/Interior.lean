module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Basic

/-! The three interior legs fit inside the next scale. An opposite
pair assigned to one sheet can be separated while the third leg is
retained on the other sheet. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Near

open NonGaussian Replica
open Harmonic.Spatial (point)

variable {n : ℕ} {ε u : ℝ} {p q v : Site} (ha : Near n u p q v)

include ha

theorem first_dist : u/4 ≤ dist (point n p) (point n v) :=
  ha.between.dist_inner ha.first

theorem second_dist : u/4 ≤ dist (point n q) (point n v) :=
  ha.between.dist_inner ha.second

theorem points_inside (hu : 16*u ≤ ε) : Inside n ε p ∧ Inside n ε q ∧ Inside n ε v :=
  ⟨Inside.mono ha.first (ha.between.scale_le hu), Inside.mono ha.second (ha.between.scale_le hu),
    ha.between.inside hu⟩

theorem clear (hu : 16*u ≤ ε) : Clear n ε u [(true,p),(true,q)] [(true,v)] := by
  obtain ⟨hp,hq,hv⟩ := ha.points_inside hu
  refine ⟨ha.pos, ha.between.scale_le hu, ?_, ?_, ?_⟩ <;>
    simp [hp,hq,hv,ha.first_dist,ha.second_dist]

theorem mixed_fit (hu : 16*u ≤ ε) : GateFit n ε u [(false,q)] [] [p] [v] := by
  obtain ⟨hp,hq,hv⟩ := ha.points_inside hu
  refine ⟨⟨ha.pos, ha.between.scale_le hu, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack,hp,hq,hv,ha.first_dist]

theorem mixed_reverse (hu : 16*u ≤ ε) : GateFit n ε u [(false,q)] [] [v] [p] :=
  (ha.mixed_fit hu).reverse

theorem surplus_fit (hu : 16*u ≤ ε) : GateFit n ε u [(false,p),(false,q)] [] [] [v] := by
  obtain ⟨hp,hq,hv⟩ := ha.points_inside hu
  refine ⟨⟨ha.pos, ha.between.scale_le hu, ?_, ?_, ?_⟩, ?_⟩ <;> simp [Gate.pack,hp,hq,hv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Near
