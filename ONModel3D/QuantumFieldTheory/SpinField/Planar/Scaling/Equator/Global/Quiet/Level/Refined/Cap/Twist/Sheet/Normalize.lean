module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Twist.Sheet.Support
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Support
import Mathlib.Tactic.Positivity

/-! Normalize the entire open frame to the physical unit disk
with the same inverse dilation and boost as the primary readout. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet

open Rigid.Special.Axis.Dilation (Space Speed)
open Thermal.Dose.Transport.Physical (scaling disk disk_dilate)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_inv
  conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground Kinematics)
open UniqueCFT.Entropy.Pulse (planeNet)
open Real (exp log)
open scoped Real

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    {u w σ d l : ℝ} {k N n j : ℕ}

def normalize (h : Speed G T) (V : ℝ → Motion H) (σ u : ℝ) (k n j : ℕ) :=
  (scaling h (log (size (breadth k) * Fan.width k n)))⁻¹ *
    Cap.Boost.motion h V σ u (Fan.width k n) (Fan.angle k n j)

theorem breadth_nonneg (k : ℕ) : 0 ≤ breadth k := by
  unfold breadth
  positivity

theorem normalize_vacuum (S : Space G T V) (h : Speed G T) (σ u : ℝ) (k n j : ℕ) :
    normalize h V σ u k n j G.vacuum = G.vacuum := by
  let b := scaling h (log (size (breadth k) * Fan.width k n))
  have hb : b G.vacuum = G.vacuum := UniqueCFT.Modular.unitary_vacuum _ _ _
  change b.symm (Cap.Boost.motion h V σ u (Fan.width k n) (Fan.angle k n j) G.vacuum) = _
  rw [Cap.Boost.vacuum S h]
  exact b.symm_apply_eq.mpr hb.symm

theorem normalize_support (K : Kinematics G) (S : Space G T V) (h : Speed G T)
    (hc : Corner.Circles G) (hm : Seamless (planeNet G.net)) (hs : |σ| = 1)
    (hu : 0 < u) (hk : 0 < k) (n j : ℕ) :
    conjugate (normalize h V σ u k n j) (planeNet G.net (frame k u n j)) ≤ disk G 1 := by
  have hp := Fan.positive hk n
  have hv := mul_pos (size_pos (breadth_nonneg k)) hp
  have hb := Cap.Boost.support K S h hc hm hs hu hp (Fan.angle k n j)
    (frame_open k u n j) (fun _ hz => transport hs hu hk hz)
  rw [normalize,conjugate_mul]
  refine (conjugate_mono _ hb).trans_eq ?_
  have he := disk_dilate h S (log (size (breadth k) * Fan.width k n)) 1
  rw [mul_one,Real.exp_log hv] at he
  rw [← he,conjugate_inv]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Twist.Sheet
end
