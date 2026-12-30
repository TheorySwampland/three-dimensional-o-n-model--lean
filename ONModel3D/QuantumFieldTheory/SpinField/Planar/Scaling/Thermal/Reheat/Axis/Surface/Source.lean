module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Axis.MagneticNet.Disk.Arm.Rigid
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Window
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Room.Common

/-! The physical data needed at a fixed length unit, with the
finite lattice comparisons kept separate from the geometry. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface

open Real Set
open Equator.Loop.Time.Lower
open Equator.Rigid.Special.Axis.MagneticNet.Disk (planar_rigid)
open Equator.Rigid.Special.Axis.Vacuum (propagates)
open UniqueCFT.Geometry.Wedge UniqueCFT.Modular.Inclusion
open UniqueCFT.Entropy UniqueCFT.Entropy.Sweep UniqueCFT.Entropy.Pulse
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H}

/-- Costs at one radius, before choosing the word or speed. -/
structure Costs (G : Ground H) : Prop where
  isolated : IsolatedCost G.vacuum (planeNet G.net)
  thin : ThinRange G.vacuum (planeNet G.net)
  exterior : ∃ C : ℝ, 0 ≤ C ∧ Short.ExteriorBound G.vacuum (planeNet G.net) C
  price : ∃ Z : ℝ, 0 ≤ Z ∧ ProbePrice G Z

structure Source (G : Ground H) where
  unit : ‖G.vacuum‖ = 1
  motion : Kinematics G
  translation : Translation H
  covariant : translation.Covariant G.net.alg
  vacuum : ∀ d, translation.op d G.vacuum = G.vacuum
  reflect : RailMotion G.net G.vacuum 0
  horizontal : HorizontalRemoval G.net
  planar : PlanarLocal (planeNet G.net)
  circles : ∀ R : ℝ, 0 < R → CircleCover (planeNet G.net) R
  outer : Notch.Outer (planeNet G.net)
  split : TypeI.LocalSplit (planeNet G.net)
  costs : ∀ s, Costs (Scale.ground G s)

namespace Source

variable (q : Source G)

include q

theorem rigid : PlanarRigid G.vacuum (planeNet G.net) :=
  planar_rigid q.motion q.reflect q.covariant q.vacuum

theorem compatible : Notch.Compatible (planeNet G.net) G.net := by
  intro A S ha hs hi
  rw [planeNet_open G.net ha]
  exact q.horizontal 0 A _ ha fun z hz _ => ⟨S,hs,hi (mem_image_of_mem _ hz),le_rfl⟩

theorem propagate : Propagates G.net := propagates q.covariant q.compatible

def rail (s : ℝ) : RailMotion (Scale.units G.net s) G.vacuum 1 :=
  Scale.motion (Scale.translated_motion q.motion q.reflect (exp s))

variable [TopologicalSpace.SeparableSpace H]

def cut : CutData q.motion.system := by
  have he : planeNet (Scale.units G.net 0) = planeNet G.net := by
    funext A
    rw [Scale.plane_smul,exp_zero,one_smul]
  have hi : IsolatedCost G.vacuum (planeNet (Scale.units G.net 0)) := (q.costs 0).isolated
  rw [he] at hi
  exact q.motion.cutData q.translation q.covariant
    (Notch.generic q.motion q.covariant q.unit q.planar (Scale.removable q.rigid q.horizontal)
      q.outer q.compatible (Notch.windows_of_isolated hi))

theorem windows (s : ℝ) : Scale.WindowData (Scale.cutData q.cut s) := by
  have hc := Scale.circle (q.circles _ (exp_pos s))
  have hs : TypeI.AnnularSplit (planeNet G.net) :=
    TypeI.annularSplit q.split (Scale.thick_of_outer q.planar q.horizontal q.outer)
  exact ⟨Scale.platform (Scale.cutData q.cut s) (q.rail s) q.unit (Scale.planar q.planar s)
    (Scale.rigid q.rigid s) hc (Scale.horizontal q.horizontal s) (Scale.propagates q.propagate s)
    (Scale.outer q.outer s) (q.costs s).isolated, hc,Scale.split q.split s,Scale.annular hs s,
    (q.costs s).thin,(q.costs s).exterior⟩

end Source
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Reheat.Axis.Surface
end
