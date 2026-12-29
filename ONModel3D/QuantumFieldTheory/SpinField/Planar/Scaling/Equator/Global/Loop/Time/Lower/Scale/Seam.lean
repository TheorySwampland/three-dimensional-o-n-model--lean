module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Split
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Lower.Scale.Radius
public import UniqueCFT.Entropy.Pulse.Reversal.Gluing
public import UniqueCFT.Entropy.Pulse.RowFamily
public import UniqueCFT.Entropy.Planar.Development

/-! The empty word identifies the disk commutant for all physical arm frames. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower

namespace Scale

open Set Real
open UniqueCFT.Geometry.Wedge
open UniqueCFT.Modular.Inclusion
open scoped Pointwise

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {K : Kinematics G}

open UniqueCFT.Entropy UniqueCFT.Entropy.Pulse UniqueCFT.Entropy.Sweep
open Metric

variable {h τ k : ℝ}

theorem disk_exterior {N : Net H} (hg : GoodTube (planeNet N) 1 (duration h [])) :
    (N.alg (UniqueCFT.Geometry.Pulse.disk 1)).commutant ≤ planeNet N {z | 1 < ‖z‖} := by
  have hi := disk_dual hg
  rw [planeNet_open N isOpen_ball,develop_ball] at hi
  apply hi.trans
  apply planeNet_monotone
  rw [closure_ball _ one_ne_zero]
  exact fun z hz => lt_of_not_ge (fun he => hz (mem_closedBall.mpr (by rwa [dist_zero_right])))

theorem seam [TopologicalSpace.SeparableSpace H]
    (D : CutData K.system) (hm : PlanarLocal (planeNet G.net))
    (hp : Propagates G.net) (hh : HorizontalRemoval G.net)
    (ha : TypeI.AnnularSplit (planeNet G.net)) (hc : CircleCover (planeNet G.net) 1)
    (hJ : Pulse.Reflection G.net G.vacuum) (V : RailMotion G.net G.vacuum 1)
    (σ : Speed 1 h τ k) (hg : GoodTube (planeNet G.net) 1 (duration h []))
    (ht : ∀ i w, Nonempty (CompactTests G.net (pathArm 1 h τ k i w))) :
    DiskSeam (V.frames K.system h τ k) 1 := by
  let u := V.frames K.system h τ k
  have hj := σ.gluing hp hc u
  have hcuts := σ.cuts_of_tests G.locality G.cyclic (compactTests_disk hm 1) ht hj u
  exact σ.disk_seam_of_split D hp hh ha hc u G.cyclic hcuts (disk_exterior (N := G.net) hg) V hJ

end Scale

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Loop.Time.Lower
end
