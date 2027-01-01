module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Peak.Final.Band.Factors

/-! Combine the four factors only after putting the
microscopic argument at the same point for both centers. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final

open Filter MeasureTheory Real Set Metric
open Source.Motion
open QFTInfra.Foundation (Point)
open Optics (Moderate)
open scoped Topology

namespace Band

open Equator.Quiet.Profile.Insertion (Frame cut cut_smooth cut_zero)
open Source.Lattice (Window)
open Source.Insertion (point_bounded point_le drive driveTest)
open Continuity (Bounded Supported)

variable {F : Frame} {w : Window}
    {m E A G B H : ℝ} {p : Chart} {y z : Point 2}

def price (B G E : ℝ) :=
  2*E*(2*(2*rate B E*fieldCost B E)*sensorCost G E)

theorem factorization (F : Frame) (w : Window) (p : Chart) (y z : Point 2) :
    Spatial.body F w p.n p.t p.s p.u y z =
      p.density y * ((weight F p y z * value F w p y z) * leg p F w y z) := by
  change p.density y * Spatial.response F w p.t p.s (p.x y) p.u z = _
  rw [Spatial.response,Spatial.length_eq p.t p.pos]
  rfl

theorem comparison (h : p.Price (exp m)) (hb : Optics.Constants F.ν B)
    (hw : 1 ≤ w.f) (hG : 0 ≤ G)
    (hg : SingleControl F w p.s m G) (hu : 0 < w.u)
    (hy : p.domain y) (hz : p.domain z) (hd : 1 ≤ exp m*‖z‖) (he : ‖y-z‖ ≤ 1) :
    Pair (price B G (exp m)) (√‖y-z‖)
      (Spatial.body F w p.n p.t p.s p.u y z) (Spatial.body F w p.n p.t p.s p.u z z) := by
  have ht : Pair (exp m) (√‖y-z‖) (p.density y) (p.density z) :=
    Pair.lipschitz ((Real.norm_eq_abs _).ge.trans (h.weight.value y hy))
      ((Real.norm_eq_abs _).ge.trans (h.weight.value z hz))
      ((Real.norm_eq_abs _).ge.trans (h.weight.slope y hy z hz)) he
  rw [factorization,factorization]
  have hp := sqrt_nonneg ‖y-z‖
  exact ht.mul (((weight_pair h hb hy hz he).mul (field_pair h hb hw hy hz he) hp).mul
    (leg_pair h hG hg hu hy hz hd) hp) hp

end Band

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Final
end
