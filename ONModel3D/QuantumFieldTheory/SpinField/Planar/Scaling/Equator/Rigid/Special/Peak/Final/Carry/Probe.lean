module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Carry.Central
import Mathlib.Tactic.Ring

/-! At each path time this carried first variation is the
ordinary nonlocal scalar response against the moving sensor. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Critical NonGaussian Filter MeasureTheory Real Set Stress.Fixed
open Source.Motion Source.Lattice
open Source (quadratic quadratic_nonneg)
open QFTInfra.Foundation (Point radius)
open UniqueCFT (specialDenom specialMap sqLength sqLength_smul)
open scoped Topology

namespace Carry

variable {t s r u v h : ℝ} {q z x y : Point 2}

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_compact)
open Equator.Quiet.Profile (gain codim)
open Source.Insertion (driveTest Curve point_bounded)

variable {F : Frame} {w : Window}

def test (F : Frame) (w : Window) (t s h : ℝ) (x : Point 2) (u : ℝ) :=
  let L := lengthLog t s x u
  let f := F.source (cut w.f) L
  Cross.first F w.u (subtraction F w (shiftTime t s x)) f
    (driveTest F f L (Source.Lattice.direction t s h x u))

theorem density_eq {W L : Point 2 → ℝ} {A : Observable}
    (ha : Cross.center F w.u A (F.source W L) = F.insert w.u 0 (F.source W L) L)
    (a : Point 2 → ℝ) (y : Point 2) :
    driveTest F (F.source W L) L a y * Cross.density F w.u A (F.source W L) y =
      a y * Single.kernel F w.u W L y := by
  simp only [driveTest,Pi.mul_apply,Cross.density,ha,Single.kernel,Single.legMean]
  rw [mul_comm (F.point y)]
  ring

theorem test_eq (hν : IsFreeBoundaryState betaChi F.ν) (hρ : 0 < F.ρ)
    (hA : IsBoundedObservable F.A) (hw : 0 < w.f)
    (hs : 0 < s) (hh : 0 < h) (hp : h ≤ ‖atPoint s x‖) (t u : ℝ) :
    test F w t s h x u = ∫ y, Source.Lattice.direction t s h x u y *
      Single.kernel F w.u (cut w.f) (lengthLog t s x u) y := by
  let L := lengthLog t s x u
  let f := F.source (cut w.f) L
  let A := subtraction F w (shiftTime t s x)
  have hc := (length_path t hs hh hp).curve hν (cut_smooth w.f).continuous (cut_compact hw)
  have hi : Cross.Prepared F w.u A f := by
    simpa only [f,L,zero_add] using Cross.Prepared.of_curve
      (Cross.translated hc u) hρ hA (subtraction_bounded hρ w (shiftTime t s x)) w.u
  have ha : Cross.center F w.u A f = F.insert w.u 0 f L := by
    simpa only [f,L,A,Source.Lattice.along,zero_smul,add_zero] using center_eq F w hs hh hp t u 0
  have hd := Source.Insertion.drive_integrable hν (cut_smooth w.f).continuous (cut_compact hw)
    (length_smooth t hs.le x u).continuous (direction_smooth t s x u hh hp).continuous
  exact (hi.first hd).2.trans (integral_congr_ae (.of_forall fun y => density_eq (w := w) ha _ y))

end Carry

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
