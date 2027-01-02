module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Bound
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Start

/-! The compressed row is determined without an inverse operator. After
one radial contraction on the test side its adjoint is the ordinary
unitary orbit of the contracted test. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution

open Critical Filter Set Metric
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Speed)
open Thermal.Dose.Transport.Physical (scaling)
open Real (log)
open scoped Topology InnerProductSpace
attribute [local instance] InnerProductSpace.complexToReal

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {R : Spacing} {r t : ℝ}
    {x y : H}
local notation "B" => planeNet G.net (ball 0 1)
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T)
local notation "U₀" => unitary (standard u v)
open ContinuousLinearMap (adjoint adjoint_inner_left adjoint_inner_right)
open Rigid.Special.Axis.Dilation (Space)
open Thermal.Dose.Transport.Physical (inversion radial heats)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open UniqueCFT.Entropy.Pressure (heat)
variable {V : ℝ → Motion H} (f : Space G T V)
local notation "A₀" => radial (inversion b) (scaling b) (heat f.clock)

theorem ratio (R : Spacing) (hR : 1 ≤ R.val) : 1/R.val ∈ Ioc (0:ℝ) 1 :=
  ⟨one_div_pos.mpr R.property,(div_le_one R.property).mpr hR⟩

theorem heated (q : Reading B G.vacuum (inversion b) (scaling b) (heat f.clock))
    (h : Supports u v b R r) (hR : 1 ≤ R.val) (hr : r ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Compare.interval) (X : Row.self B) :
    row u v b h (A₀ r (Row.quarter u v X)) t =
      A₀ (1/R.val) (U₀ t (Row.quarter u v X)) := by
  let C := Carry.send (Coefficient.shrink f b hr) X
  let D := Carry.send (h t ht) C
  let Y := Carry.move (automorphism u v t) X
  have hc : C.val G.vacuum = scaling b (log r) (X.val G.vacuum) :=
    Carry.send_val (Coefficient.scale_fixed b r) _ X
  have hd : D.val G.vacuum = scaling b (log (1/R.val)) (Y.val G.vacuum) := by
    rw [show D.val G.vacuum = motion u v b R r t (C.val G.vacuum) from
      Carry.send_val (vacuum u v b R r t) (h t ht) C,hc]
    rw [show Y.val G.vacuum = U₀ t (X.val G.vacuum) from Cone.modular u v t X]
    exact congrArg (fun V : Motion H => V (X.val G.vacuum)) (cancel u v b R r t)
  have he : Row.quarter u v Y = U₀ t (Row.quarter u v X) :=
    (Carry.move_quarter u v u v (automorphism u v t) (unitary_vacuum u v t) X).symm
  have hh : Row.quarter u v C = A₀ r (Row.quarter u v X) :=
    Filtered.shrink (heats b f) q hr X C hc
  rw [← he,← hh,row_eq _ _ _ _ _ ht,Carry.apply_push]
  exact Filtered.shrink (heats b f) q (ratio R hR) Y D hd

theorem preimage (q : Reading B G.vacuum (inversion b) (scaling b) (heat f.clock))
    (h : Supports u v b R r) (hR : 1 ≤ R.val) (hr : r ∈ Ioc (0:ℝ) 1)
    (ht : t ∈ Compare.interval) (y : H) :
    A₀ r ((Carry.push u v u v (vacuum u v b R r t) (h t ht)).adjoint y) =
      U₀ (-t) (A₀ (1/R.val) y) := by
  refine Cone.total u v fun X => ?_
  have hh := heated u v b f q h hR hr ht X
  rw [row_eq _ _ _ _ _ ht] at hh
  rw [← (heats b f).radial_symmetric hr,adjoint_inner_left,hh,
    (heats b f).radial_symmetric (ratio R hR),Cone.pull]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
