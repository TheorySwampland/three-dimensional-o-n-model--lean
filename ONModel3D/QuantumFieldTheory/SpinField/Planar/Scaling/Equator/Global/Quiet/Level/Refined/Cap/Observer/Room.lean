module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Observer.Width
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Boost.Collar.Word
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Global.Quiet.Level.Refined.Cap.Coefficient.Clock
import Mathlib.Tactic.Linarith

/-! An exact factorization of the modular image of a thickened unit disk leaves a clock translation, a dilation, and an automorphism of the standard disk. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer

open Filter Set
open Real (exp log)
open scoped Topology
open Boost.Collar (angle distance positive coordinate square)
variable {b t p R r K : ℝ}
open Rigid.Special.Axis.Dilation (Space Speed core core_mono)
open Thermal.Dose.Transport.Physical (scaling clock disk disk_standard disk_dilate cones)
open UniqueCFT.Geometry.Wedge (Motion Translation conjugate conjugate_mul conjugate_mono)
open UniqueCFT.Modular.Inclusion (Ground)
open UniqueCFT.Modular (Cyclic unitary standard automorphism)
open UniqueCFT.Entropy.Pulse (planeNet)
open Metric

variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {G : Ground H} {T : Translation H} {V : ℝ → Motion H}
    (S : Space G T V) (h : Speed G T)
    (u : Cyclic (planeNet G.net (ball 0 1)) G.vacuum)
    (v : Cyclic (planeNet G.net (ball 0 1)).commutant G.vacuum)
local notation "d₁" => disk_standard h one_pos
local notation "u₁" => unitary (standard (d₁).1 (d₁).2)
local notation "D₁" => planeNet G.net (ball 0 1)


include S in
theorem word (hp : 0 < p) (hb : |b| < 1) (hd : |p*b| < 1) :
    u₁ (angle b) * scaling h (log p) =
      clock T (offset p b) * scaling h (width p b) * u₁ (angle (p*b)) := by
  have he : u₁ (angle b) * scaling h (log p) = clock T b * scaling h (width p b) *
      clock T (-(p*b)) * u₁ (angle (p*b)) := by
    rw [angle,angle,Boost.disk_word S h hb,Boost.disk_word S h hd,
      mul_assoc _ (Thermal.Dose.Transport.Physical.turn _ _) _,
      Boost.opposite_slide S h,Real.exp_log hp]
    rw [width,sub_eq_add_neg (_+_) _,(scaling h).add,(scaling h).add,
      (scaling h).neg,(clock T).neg]
    simp only [mul_assoc,inv_mul_cancel_left]
  rw [he,mul_assoc (clock T b) _ (clock T _),(cones h S).scale,
    ← mul_assoc (clock T b) (clock T _),← (clock T).add]
  rfl

include S h in
theorem inside (hR : 1 < R) (ht : |t| ≤ K+2)
    (hp : 1 ≤ p) (hi : p ≤ 1+Boost.Collar.gap K) (hm : 2*(p-1) ≤ (R-1)*Boost.Collar.gap K) :
    conjugate (unitary (standard u v) t) (disk G p) ≤ disk G R := by
  obtain ⟨b,hb,rfl⟩ := coordinate t
  obtain ⟨hd,he⟩ := enclosing hR hb ht hp hi hm
  have h₀ : 0 < p := zero_lt_one.trans_le hp
  have heq : disk G p = conjugate (scaling h (log p)) (disk G 1) := by
    rw [disk_dilate h S,Real.exp_log h₀,mul_one]
  rw [Coefficient.same_group u v (d₁).1 (d₁).2 (Timelike.disk_one G),
    heq,← conjugate_mul,word S h h₀ hb hd,conjugate_mul,automorphism,conjugate_mul,
    disk_dilate h S,mul_one]
  exact (Boost.Collar.translated S _ _).trans (G.net.mono (core_mono he))

include S in
theorem room (hR : 1 < R) (ht : |t| ≤ K+2)
    (hr : r ∈ Ioo (0:ℝ) 1) (hi : 1/r ≤ 1+Boost.Collar.gap K)
    (hm : 2*(1/r-1) ≤ (R-1)*Boost.Collar.gap K) :
    conjugate (scaling h (log (1/R)) * unitary (standard u v) t * scaling h (log (1/r)))
      D₁ ≤ D₁ := by
  have h₀ := zero_lt_one.trans hR
  have he := inside S h u v hR ht ((one_le_div hr.1).mpr hr.2.le) hi hm
  have he₁ : conjugate (scaling h (log (1/r))) D₁ = disk G (1/r) := by
    rw [Timelike.disk_one,disk_dilate h S,Real.exp_log (one_div_pos.mpr hr.1),mul_one]
  rw [mul_assoc,conjugate_mul,conjugate_mul,he₁]
  refine (conjugate_mono _ he).trans ?_
  rw [Timelike.disk_one,disk_dilate h S,Real.exp_log (one_div_pos.mpr h₀),div_mul_cancel₀ _ h₀.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Quiet.Level.Refined.Cap.Observer
end
