module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Family
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Radius
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Ward.Evolution.Pair
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Cone.Probe.Margin
import Mathlib.Tactic.Linarith

/-! Choose one collar for the whole real time interval. At time zero the evolved row agrees with the actual reading on the prescribed enclosing disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Critical Filter Set
open Real (log exp)
open Planar.Recovery.Plane (space)
open UniqueCFT.Modular
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate)
open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (Heats radial scaling)
open Thermal.Dose.Transport.Physical.Quarter (Reading)
open Ward.Evolution (Supports row row_eq)
open Ward.Compare (interval zero_mem)
open Metric
open scoped Topology InnerProductSpace Real
attribute [local instance] InnerProductSpace.complexToReal
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {J : Conjugation H} {p : ℝ → H →L[ℂ] H}
    {X : ℝ → H} {x y : H} {R : Spacing} {r t d : ℝ}
local notation "D₁" => planeNet G.net (ball 0 1)
variable (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
    (b : Speed G T) (F : Space G T V)
    (q : Reading (planeNet G.net (ball 0 1)) G.vacuum J (scaling b) p)
    (hh : Heats J (scaling b) p)
    (f : Compatible J (scaling b) p X)
    (a : Supports u v b R r)
local notation "A₁" => radial J (scaling b) p
local notation "E₁" => standard u v
local notation "U₁" => unitary (standard u v)
local notation "Y₁" => row u v b a (X r)
local notation "L₁" => Submodule.topologicalClosure (LinearMap.range (Row.quarter u v))


theorem interval_bound (ht : t ∈ interval) : |t| ≤ 0+2 :=
  abs_le.mpr ⟨by linarith only [ht.1],by linarith only [ht.2]⟩

theorem shrink_radius (hR : 1 < R.val) : 1/R.val ∈ Ioo (0:ℝ) 1 :=
  ⟨one_div_pos.mpr R.property,(div_lt_one R.property).mpr hR⟩

include F in
theorem choose (hR : 1 < R.val) :
    ∃ r : ℝ, r ∈ Ioo (0:ℝ) 1 ∧ 1/R.val ≤ r ∧ (r*r)⁻¹ ≤ 1+Boost.Collar.gap 0 ∧
      Supports u v b R r := by
  obtain ⟨r,⟨hr,hi⟩,hl,he⟩ := ((close_to_one 0).and (supported F b u v hR 0)).exists
  exact ⟨r,hr,hl,Cone.Probe.smaller (Cone.Probe.product ⟨hr.1,hr.2.le⟩) hi,
    fun t ht => he t (interval_bound ht)⟩

theorem zero_motion (R : Spacing) (r : ℝ) (hr : 0 < r) :
    Ward.Evolution.motion u v b R r 0 = scaling b (log ((1/R.val)/r)) := by
  rw [Ward.Evolution.motion,unitary_zero,mul_one,← (scaling b).add,← Real.log_mul
    (one_div_pos.mpr R.property).ne' (one_div_pos.mpr hr).ne',show 1/R.val*(1/r)=1/R.val/r by ring]

include q hh f in
theorem origin (hr : r ∈ Ioo (0:ℝ) 1) (hR : 1 < R.val)
    (hi : 1/R.val ≤ r) (hx : X r ∈ L₁) : Y₁ 0 = X (1/R.val) := by
  rw [row_eq u v b a _ zero_mem,f _ (shrink_radius hR) _ hr hi]
  let L := Carry.push u v u v (Ward.Evolution.vacuum u v b R r 0) (a _ zero_mem)
  refine closure_minimal (s := (LinearMap.range (Row.quarter u v) : Set H))
    (t := {x | L x = A₁ ((1/R.val)/r) x}) ?_
    (isClosed_eq L.continuous (A₁ _).continuous) hx
  rintro _ ⟨Z,rfl⟩
  change L (Row.quarter u v Z) = A₁ _ (Row.quarter u v Z)
  unfold L
  rw [Carry.apply_push]
  exact Filtered.shrink hh q (ratio (shrink_radius hR) hr hi) Z _
    ((Carry.send_val (Ward.Evolution.vacuum u v b R r 0) (a _ zero_mem) Z).trans
      (congrArg (fun U : Motion H => U (Z.val G.vacuum)) (zero_motion u v b R r hr.1)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
