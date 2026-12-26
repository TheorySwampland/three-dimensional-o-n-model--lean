module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Fit.Interior

/-! Marking one site of the next annulus. In a neutral word the two
copies of this site are on opposite sheets. In an excess word the
remaining same-sheet pairs stay separated at the original scale. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Between

open NonGaussian Replica
open Harmonic.Spatial (point)

variable {n : ℕ} {ε r u : ℝ} {p q v w : Site} (hw : Between n r w) (hr : 16*r ≤ ε)

include hw hr

theorem single_fit (hp : Inside n r p) : GateFit n ε r [(false,w)] [] [p] [w] := by
  refine ⟨⟨hw.pos, hw.scale_le hr, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, hw.inside hr, hp.mono (hw.scale_le hr), hw.dist_inner hp]

theorem single_reverse (hp : Inside n r p) : GateFit n ε r [(false,w)] [] [w] [p] :=
  (hw.single_fit hr hp).reverse

theorem single_excess (hp : Inside n r p) : GateFit n ε r [(false,p),(false,w)] [] [] [w] := by
  refine ⟨⟨hw.pos, hw.scale_le hr, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, hw.inside hr, hp.mono (hw.scale_le hr)]

variable (ha : Near n u p q v) (hu : 16*u ≤ r)

include ha hu

theorem triple_fit : GateFit n ε u [(false,w)] [] [p,q] [v,w] := by
  have he := hw.scale_le hr
  have hle := ha.between.scale_le hu
  obtain ⟨hp,hq,hv⟩ := ha.points_inside hu
  have hd : u/4 ≤ r/4 := div_le_div_of_nonneg_right hle (by norm_num)
  refine ⟨⟨ha.pos, hle.trans he, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, hw.inside hr, hp.mono he, hq.mono he, hv.mono he,
      ha.first_dist, ha.second_dist, hd.trans (hw.dist_inner hp), hd.trans (hw.dist_inner hq)]

theorem triple_reverse : GateFit n ε u [(false,w)] [] [v,w] [p,q] :=
  (hw.triple_fit hr ha hu).reverse

theorem triple_excess :
    GateFit n ε u [(false,p),(false,q),(false,w)] [(false,v)] [] [w] := by
  have he := hw.scale_le hr
  have hle := ha.between.scale_le hu
  obtain ⟨hp,hq,hv⟩ := ha.points_inside hu
  have hd : u/4 ≤ dist (point n w) (point n v) := by
    rw [dist_comm]
    exact (div_le_div_of_nonneg_right hle (by norm_num : (0 : ℝ) ≤ 4)).trans (hw.dist_inner hv)
  refine ⟨⟨ha.pos, hle.trans he, ?_, ?_, ?_⟩, ?_⟩ <;>
    simp [Gate.pack, hw.inside hr, hp.mono he, hq.mono he, hv.mono he,
      ha.first_dist, ha.second_dist, hd]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Collision.Odd.Between
