module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Return
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Alignment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Cone

/-! The composite physical motion sends arbitrarily small
neighborhoods of a punctured planar window into the double cone
determined by its boosted hyperboloid image. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost

open Rigid.Special.Axis.Dilation (Space Speed core unit)
open Thermal.Dose.Transport.Physical (inversion scaling clock turn disk)
open UniqueCFT.Geometry.Wedge (Motion Point Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics boostAt)
open UniqueCFT.Entropy.PulseWord.Algebra (Conjugation)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {U W : Motion H} {J : Conjugation H} {p q x y : Point}
    {u w σ t r : ℝ} {z : ℂ}

open UniqueCFT.Cap (rotate)
open UniqueCFT.Geometry.Wedge (boost)
open UniqueCFT.Geometry.Pulse (plane position time)
open Rigid.Special.Axis.Dilation (core_open)
open Corner (Circles)
open Twist

variable (K : Kinematics G) (S : Space G T V) (h : Speed G T)

include K S

theorem lorentz_carries (hs : |σ| = 1) (hw : 0 < w) (a : ℝ) (p : ℝ × ℂ) :
    Carries G (conjugate (lorentz G V σ w a)) (event p.1 p.2)
      (event (Sheet.boost σ w (Fan.point a) p).1 (Sheet.boost σ w (Fan.point a) p).2) := by
  rw [← aligned hs hw]
  exact ((rotate_carries (π/2) _ S).mul
    (boost_carries (Real.exp_pos (σ*log w)) _ K)).mul (rotate_carries (a-π/2) _ S)

theorem neighborhood (hc : Circles G) (hs : |σ| = 1) (hu : 0 < u) (hw : 0 < w)
    (a : ℝ) (hz : z ≠ 0) (hb : ‖z‖ < 1)
    (hp : Sheet.boost σ w (Fan.point a) (Sheet.inverse σ u z) ∈ Sheet.cone r) :
    ∃ A : Set Point, IsOpen A ∧ plane z ∈ A ∧
      conjugate (motion h V σ u w a) (G.net.alg A) ≤ disk G r := by
  have hw' := (lorentz_carries K S hs hw a (Sheet.inverse σ u z)).mul
    (chart_carries K S h hc hs hu hz hb)
  refine hw' (core r) (core_open r) ?_
  simp only [core,Set.mem_ofPred_eq,event_position,event_time]
  rw [add_comm]
  exact hp

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
