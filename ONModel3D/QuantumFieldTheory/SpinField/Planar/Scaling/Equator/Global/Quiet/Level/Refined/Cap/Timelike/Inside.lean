module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Timelike.Point
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Motion
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Row.Space
public import UniqueCFT.Entropy.Pulse.Net
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Actual

/-! A local real vacuum vector can be moved with its algebra and
recovered in the plane net with no choice of a different vacuum. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike

open UniqueCFT.Geometry.Wedge (Point boost Motion Translation conjugate mem_conjugate)
open UniqueCFT.Geometry.Pulse (plane position time)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt boostAt_eq)
open UniqueCFT.Modular.Table (translation translate_eq)
open UniqueCFT.Entropy.Pulse (planeNet planeNet_open)
open Rigid.Special.Axis.Dilation (Space Speed core unit core_open core_mono)
open Thermal.Dose.Transport.Physical (clock scaling disk disk_dilate)
open Real (exp log)
open Set Metric

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {x y : H} {a t r b : ℝ} {p : Point} {w : ℂ}

local notation "B" => planeNet G.net (ball 0 1)
local notation "W" => boostAt G.vacuum (G.net.cut 0)

open Thermal.Dose.Transport.Physical (develop_disc)

theorem disk_one (G : Ground H) : planeNet G.net (ball 0 1) = disk G 1 := by
  rw [planeNet_open _ isOpen_ball,disk,← develop_disc]
  rfl

def Inside (G : Ground H) (r : ℝ) (x : H) : Prop :=
  ∃ Z : Row.self (disk G r), Z.val G.vacuum = x

theorem inside (X : Row.self B) : Inside G 1 (X.val G.vacuum) := by
  refine ⟨⟨X.val,?_,X.property.2⟩,rfl⟩
  rw [← disk_one]
  exact X.property.1

namespace Inside

theorem row (hx : Inside G r x) (hr : r ≤ 1) :
    ∃ X : Row.self B, X.val G.vacuum = x := by
  obtain ⟨X,rfl⟩ := hx
  refine ⟨⟨X.val,?_,X.property.2⟩,rfl⟩
  rw [disk_one]
  exact G.net.mono (core_mono hr) X.property.1

theorem move (hx : Inside G r x) {U : Motion H} (hu : U G.vacuum = G.vacuum)
    (hm : conjugate U (disk G r) ≤ disk G b) : Inside G b (U x) := by
  obtain ⟨X,rfl⟩ := hx
  have he : U.conjStarAlgEquiv X.val ∈ conjugate U (disk G r) := by
    rw [mem_conjugate,StarAlgEquiv.symm_apply_apply]
    exact X.property.1
  refine ⟨⟨_,hm he,by rw [← map_star,X.property.2]⟩,?_⟩
  change U.conjStarAlgEquiv X.val G.vacuum = _
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
    show U.symm G.vacuum = G.vacuum by rw [LinearIsometryEquiv.symm_apply_eq,hu]]

theorem dilate (hx : Inside G r x) (S : Space G T V) (h : Speed G T) (a : ℝ) :
    Inside G (exp a*r) (scaling h a x) :=
  hx.move (show scaling h a G.vacuum = G.vacuum from UniqueCFT.Modular.unitary_vacuum _ _ _)
    (disk_dilate h S a r).le

theorem normalize (hx : Inside G r x) (S : Space G T V) (h : Speed G T) (hr : 0 < r) :
    ∃ X : Row.self B, scaling h (log r) (X.val G.vacuum) = x := by
  have he := hx.dilate S h (-log r)
  rw [Real.exp_neg,Real.exp_log hr,inv_mul_cancel₀ hr.ne'] at he
  obtain ⟨X,hX⟩ := he.row le_rfl
  refine ⟨X,?_⟩
  rw [hX,(scaling h).neg]
  exact LinearIsometryEquiv.apply_symm_apply _ _

end Inside

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Timelike
end
