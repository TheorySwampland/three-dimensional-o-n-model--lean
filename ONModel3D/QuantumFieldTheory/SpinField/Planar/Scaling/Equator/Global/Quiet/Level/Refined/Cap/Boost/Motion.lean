module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Vacuum
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Interval

/-! Unitary implementation of the returning hyperboloid chart and the
signed longitudinal boost in a fixed spatial frame. -/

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

open UniqueCFT.Modular (modularConjugation_vacuum unitary_vacuum)
open UniqueCFT.Modular.Inclusion (boostAt_eq)
open Thermal.Dose.Transport.Physical (turn_apply disk_standard)

/-- Special time translation, positive dilation, then a time translation. -/
def chart (h : Speed G T) (σ u : ℝ) : Motion H :=
  clock T (σ*u) * scaling h (log (2*u)) * turn (inversion h) (clock T (-σ))

/-- Rotate the chosen axis onto the positive imaginary axis, apply
a wedge boost, then write this axis as the first real coordinate. -/
def lorentz (G : Ground H) (V : ℝ → Motion H) (σ w a : ℝ) : Motion H :=
  V (π/2) * boostAt G.vacuum (G.net.cut 0) (exp (σ*log w)) * V (a-π/2)

def motion (h : Speed G T) (V : ℝ → Motion H) (σ u w a : ℝ) : Motion H :=
  lorentz G V σ w a * chart h σ u

variable (S : Space G T V) (h : Speed G T)

include S

theorem chart_vacuum (σ u : ℝ) : chart h σ u G.vacuum = G.vacuum := by
  have hJ : (inversion h).act G.vacuum = G.vacuum :=
    modularConjugation_vacuum (disk_standard h one_pos).1 (disk_standard h one_pos).2
  have ht (v : ℝ) : clock T v G.vacuum = G.vacuum := S.fixed _
  have hs (d : ℝ) : scaling h d G.vacuum = G.vacuum := unitary_vacuum _ _ _
  change clock T (σ*u) (scaling h (log (2*u)) (turn (inversion h) (clock T (-σ)) G.vacuum)) = _
  rw [turn_apply,hJ,ht,hJ,hs,ht]

theorem lorentz_vacuum (σ w a : ℝ) : lorentz G V σ w a G.vacuum = G.vacuum := by
  change V (π/2) (boostAt G.vacuum (G.net.cut 0) (exp (σ*log w))
    (V (a-π/2) G.vacuum)) = _
  rw [(S.turn _).vacuum,boostAt_eq G.base,unitary_vacuum,(S.turn _).vacuum]

theorem vacuum (σ u w a : ℝ) : motion h V σ u w a G.vacuum = G.vacuum := by
  change lorentz G V σ w a (chart h σ u G.vacuum) = _
  rw [chart_vacuum S h,lorentz_vacuum S]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Boost
end
