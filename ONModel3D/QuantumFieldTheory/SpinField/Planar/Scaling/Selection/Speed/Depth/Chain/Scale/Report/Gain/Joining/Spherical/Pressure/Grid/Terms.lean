module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Registration
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Cost.Display

/-! The slope and radius requirements use only the uniform graph costs and the geometric packing constants. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid


open Finset Atlas Pressure.Geometry
open Spherical.Projection (Canvas)
open Acceleration.Scalar (Hull embed)
open scoped Classical

variable {n b : ℕ} {A : ℝ} {ha : 0 ≤ A}
    {G : Type} [NormedAddCommGroup G] [NormedSpace ℝ G]

open Reference Translation.Vacuum Network.Flow
open Spherical.Projection.Registration (Model)
open Spherical.Projection.Carrier
open Cost (Stage)
variable {κ E U : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup U] [NormedSpace ℝ U] {F : Frame κ} {M : Model F}
    {c D B p δ R Z H L C : ℝ} {k : ℕ}
    (x : Record (n*b) ha (Common E)) (y : Record n ha (Common E))
    (w : Stage M E U n b ha c D B)

set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 140000

def multiple (c D B p δ : ℝ) (b : ℕ) :=
  multiplier δ (c*(extra b p D*D)*B*2)

structure Terms (w : Stage M E U n b ha c D B) (k : ℕ) (p δ R Z H L C : ℝ) : Prop where
  radius : 0 < R
  power : 0 ≤ p
  grid : Geometry.Price n b ha w.positive k (M.toll A) δ
  capacity : Capacity n b A (D*(5*R)) ((H+D)*(5*R)) Z (multiple c D B p δ b)
  contact : Record.Acceptable A D R
  scalar : Cauchy.price R (3/2*(D*(5*R))) ≤ C
  packet : Cauchy.price R (2*(2*Z)) ≤ C
  slope : 15*D ≤ L

include w in
theorem base : (1:ℝ) ≤ b := by exact_mod_cast w.positive

namespace Terms
variable {w} (q : Terms w k p δ R Z H L C)

include q in
theorem charge : 1 ≤ extra b p D := by
  have h : 1 ≤ (b:ℝ)^p := Real.one_le_rpow (base w) q.power
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le h w.minimum) (by norm_num)

def display (q : Terms w k p δ R Z H L C) : Cost.Display M E U (Cell n) k b p D where
  z := Cell.center
  scale := 1/(n:ℝ)
  S := w.S
  P := w.P
  base := base w
  power := q.power
  bound := w.cost

end Terms

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Pressure.Grid
end
