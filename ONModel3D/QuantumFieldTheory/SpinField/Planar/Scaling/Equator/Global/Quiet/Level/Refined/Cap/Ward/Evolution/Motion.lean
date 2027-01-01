module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Compare.Relation
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Orbit
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Motion

/-! A modular time step inside two fixed concentric charts. The source
chart has inverse radius r, and the target has radius R. -/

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

def motion (R : Spacing) (r t : ℝ) : Motion H :=
  scaling b (log (1/R.val)) * U₀ t * scaling b (log (1/r))

theorem vacuum (R : Spacing) (r t : ℝ) :
    motion u v b R r t G.vacuum = G.vacuum := by
  change scaling b _ (U₀ t (scaling b _ G.vacuum)) = _
  rw [show scaling b (log (1/r)) G.vacuum = G.vacuum from unitary_vacuum _ _ _,
    unitary_vacuum u v]
  exact unitary_vacuum _ _ _

def Supports (R : Spacing) (r : ℝ) : Prop :=
  ∀ t ∈ Compare.interval, conjugate (motion u v b R r t) B ≤ B

def row (h : Supports u v b R r) (x : H) (t : ℝ) :=
  Carry.push u v u v (vacuum u v b R r (Compare.clip t))
    (h _ (Compare.clip_mem t)) x

theorem row_eq (h : Supports u v b R r) (x : H) (ht : t ∈ Compare.interval) :
    row u v b h x t = Carry.push u v u v (vacuum u v b R r t) (h t ht) x := by
  unfold row
  simp only [Compare.clip_eq ht]

theorem cancel (R : Spacing) (r t : ℝ) :
    motion u v b R r t * scaling b (log r) = scaling b (log (1/R.val)) * U₀ t := by
  rw [motion,mul_assoc,← (scaling b).add,one_div r,Real.log_inv,neg_add_cancel,
    (scaling b).zero,mul_one]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Ward.Evolution
end
