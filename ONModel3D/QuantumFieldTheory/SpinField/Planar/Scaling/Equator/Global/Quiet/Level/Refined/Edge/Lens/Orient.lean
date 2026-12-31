module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Edge.Lens.Pull
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Select the orientation in which the first clipped difference lies to the right. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge

open Filter Metric Set
open Complex (I)
open Corner Corner.Thin
open scoped ComplexConjugate ENNReal Topology
open UniqueCFT.Entropy.PulseWord.Algebra (chargeAt)
open UniqueCFT.Entropy.Pulse (planeNet)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Geometry.Pulse (above)

variable {a b p q z : ℂ} {r s c C h : ℝ}

open UniqueCFT.Modular

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {P Q Z : Set ℂ}

namespace Lens

def narrow (c C : ℝ) := c*min 1 c/(16*C^2)
def wide (c C : ℝ) := 2*C/min 1 c
def rise (c C : ℝ) := 2*C^2/c^2

theorem positive (hpa : dist p a = r) (hpb : dist p b = s)
    (hqa : dist q a = r) (hqb : dist q b = s)
    (hc : 0 < c) (hh : 0 < h) (ht : h ≤ 1)
    (hr : r ∈ Icc c C) (hd : c*h ≤ dist p q)
    (hu : Angle a b p (rise c C*h)) (hz : z ∈ lensTip a b p q r s h) :
    fan a p q z ∈ right (narrow c C*h^15) (wide c C/h^15) (rise c C*h) := by
  have hC := hc.trans_le (hr.1.trans hr.2)
  have ha := dist_pos.mp (lt_of_lt_of_eq (hc.trans_le hr.1) hpa.symm)
  have hn := dist_pos.mp ((mul_pos hc hh).trans_le hd)
  have hv := hu.forward ((faces hpa hqa hn).mpr hz.1.1)
    (not_lt.mp (mt (side hpb hqb hn ha).mp hz.1.2))
  have hl : min 1 c * h^15 ≤ h^15 := mul_le_of_le_one_left (by positivity) (min_le_left ..)
  have hm : min 1 c * h^15 ≤ dist q p := by
    rw [dist_comm]
    refine (mul_le_mul (min_le_right ..) ?_ (by positivity) hc.le).trans hd
    simpa only [pow_one] using pow_le_pow_of_le_one hh.le ht (by decide : 1 ≤ 15)

  obtain ⟨he,hf⟩ := annulus hpa hqa hc hr (by positivity)
    (hl.trans (hz.2.trans (min_le_left ..))) (hl.trans (hz.2.trans (min_le_right ..))) hm
  refine ⟨?_,((Complex.re_le_norm _).trans hf).trans_eq ?_,hv.2.1⟩
  · unfold narrow
    rw [show c*min 1 c/(16*C^2)*h^15 = c*(min 1 c*h^15)/(8*C^2)/2 by field_simp; norm_num]
    linarith only [he,hv.2.2]
  unfold wide
  rw [div_div]

theorem negative (hpa : dist p a = r) (hpb : dist p b = s)
    (hqa : dist q a = r) (hqb : dist q b = s) (hn : p ≠ q) (hr : 0 < r)
    {w : ℝ} (hu : Angle a b p w) (hz : z ∈ ball b s \ ball a r) :
    fan a p q z ∈ rear w := by
  have ha := dist_pos.mp (lt_of_lt_of_eq hr hpa.symm)
  exact hu.back (not_lt.mp (mt (faces hpa hqa hn).mp hz.2))
    ((side hpb hqb hn ha).mpr hz.1)

def Cap (G : Ground H) (c C h : ℝ) :=
  ∀ P Q Z, Changes (above 0) (right (narrow c C*h^15) (wide c C/h^15) (rise c C*h))
    (rear (rise c C*h)) P Q Z → fare G P Q Z ≤ ENNReal.ofReal (h ^ ((5:ℝ)/4))

end Lens

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Edge
end
