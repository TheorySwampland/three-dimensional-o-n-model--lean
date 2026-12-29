module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Pole
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Plane.Box
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Price.Seam
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Loop.Time.Bound.Round
import Mathlib.Tactic.Linarith

/-! The annular slit and the two separated mutual informations give
a uniform two-sided bound on the lattice pole. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical

open Set MeasureTheory StatisticalMechanics
open NonGaussian (betaChi)
open UniqueCFT.Entropy.Sweep
open UniqueCFT.Entropy.Sweep.ArcLoop

theorem pole_price {ν : ProbabilityMeasure (SpinConfiguration 2)} (hν : IsFreeBoundaryState betaChi ν) :
    ∃ C : ℝ, ∀ R r, 0 < r → r < R → R < 2*r → |Loop.Ratio.pole (Plane.entropy ν) R r| ≤ C := by
  have hs := Plane.strip hν
  obtain ⟨w,hw,hshape⟩ := Price.pole hs
  obtain ⟨D,hD⟩ := Price.slit_bound hν hw
  obtain ⟨C,d,hd⟩ := Loop.Time.Bound.round hν
  let E := 2*separatorBound (Plane.entropy ν {0}) C d
  refine ⟨max D E,fun R r hr hR hu => abs_le.mpr ⟨?_,?_⟩⟩
  · obtain ⟨_,_,_,g,hg⟩ := hshape R r hr hR hu
    exact (neg_le_neg (le_max_left D E)).trans ((neg_le_neg (hD g)).trans hg)
  · have hg : Gap (R+r) r := ⟨hr,by linarith only [hr,hR]⟩
    have hl : r ≤ 2*R := by linarith only [hr,hR]
    rw [Loop.Ratio.pole_eq hs.site hg]
    exact ((sub_le_self _ (actual_positive hs.submod hg).gap).trans
      ((actual_placed _ hg).info hd hs (Plane.box hν).exterior (hr.trans hR) hr hl hu.le)).trans
      (le_max_right D E)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Physical
end
