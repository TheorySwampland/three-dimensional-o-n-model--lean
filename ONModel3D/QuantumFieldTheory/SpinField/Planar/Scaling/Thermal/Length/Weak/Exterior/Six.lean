module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak.Exterior.Reflect
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Remote.Peak
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Current.Twist.Row.Label.Anchor
import Mathlib.Tactic.Abel

/-! The reflected mixed insertion is a genuine six-point function. Exchange against the full-length dipole leaves two three-point terms and a single charged two-point term. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram NonGaussian Bridge Dipole
open Ring.Lattice.Certificate renaming phase → spinPhase
open Ring.Lattice.Certificate (echo reflect)
open QFTInfra.LatticeMaximalCorrelation (Normal)
open NonGaussian.Qualification (amplitude)
open NonGaussian.Threshold (axial)
open Return (Active)
open Decay.Radial (rad mem_box_iff)
open Critical (pointDecayConstant pointDecayConstant_pos mem_box_norm)
open Current.Twist.Row.Jump (guide tile mem_tile)
open scoped ComplexConjugate

namespace Exterior

variable {β : Band} {i j : ℕ} {n : Normal} {k : ℤ}

theorem echo_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (n : Normal)
    (k : ℤ) (x v : Site) :
    echo ν n k (signal x v) = Dipole.mixed ν (n.mirror k x) x v (n.mirror k v) := by
  refine integral_congr_ae (ae_of_all _ fun σ => ?_)
  let a := spinPhase σ x
  let b := spinPhase σ v
  let c := spinPhase σ (n.mirror k x)
  let d := spinPhase σ (n.mirror k v)
  change (((b / (a*a) : Circle) : ℂ) * conj ((d / (c*c) : Circle) : ℂ)).re =
    ((↑(c^2 / a^2 * (b/d)) : ℂ)).re
  rw [← Circle.coe_inv_eq_conj,← Circle.coe_mul]
  exact congrArg (fun u : Circle => (u : ℂ).re) (by
    apply Additive.ofMul.injective
    simp only [ofMul_mul,ofMul_inv,ofMul_div,ofMul_pow]
    abel)

private theorem cost {e u g d b B a A m : ℝ} (hu : 0 < u) (hd : 0 < d)
    (hb : 0 < b) (hg : d * u ≤ g) (hA : 0 < A)
    (hm : B * a ≤ m * b * u) (hn : 0 ≤ B * a)
    (h : e * g ≤ B ^ 2 * (2*a^2) + (A*b*u) * (A*b*u)) :
    e ≤ ((2*m^2+A^2)/d) * b^2 * u := by
  have h₁ : 0 ≤ ((2*m^2+A^2)/d) * b^2 * u := by positivity
  apply le_of_mul_le_mul_right _ ((mul_pos hd hu).trans_le hg)
  refine h.trans (le_trans ?_ (mul_le_mul_of_nonneg_left hg h₁))
  field_simp
  linarith only [pow_le_pow_left₀ hn hm 2]

theorem radius (n : Normal) {s : ℕ} (hk : k.natAbs = 21*(8*s)) :
    dist 0 (n.mirror k 0) = (↑(168*s:ℕ):ℝ) := by
  rw [n.dist_mirror,map_zero,Int.cast_zero,sub_zero,← Int.cast_abs,
    Int.abs_eq_natAbs,hk,← Nat.mul_assoc]
  norm_num

private theorem guide_upper (β : Band) {x y : Site}
    (hxy : dist x y = (↑(168*2^i:ℕ):ℝ)) :
    guide β x y ≤ pointDecayConstant * Packing.density β i := by
  have he : rad (y-x) = 168*2^i := by
    rw [dist_comm,dist_eq_norm] at hxy
    apply le_antisymm
    · exact mem_box_iff.mp (mem_box_norm.mpr hxy.le)
    · have h : y-x ∈ box (rad (y-x)) := mem_box_iff.mpr le_rfl
      exact Nat.cast_le.mp (hxy.ge.trans (mem_box_norm.mp h))
  have hb := free_regular (in_band β.property)
  exact le_trans (hb.axial_antitone (show 2^i ≤ rad (y-x)/16 by rw [he]; omega))
    (Record.Axis.regular_upper hb (one_le_pow₀ one_le_two))

private theorem step {x y v u : Site} {A M d : ℝ}
    (hij : j+1 ≤ i) (hd : 0 < d) (hA : 0 < A)
    (hD : ∀ z ∈ box (168*2^i), d * Packing.density β i ≤ spinTwoPoint (XY.freeState β) z)
    (hxy : dist x y = (↑(168*2^i:ℕ):ℝ))
    (hxv : (2:ℝ)^j < dist x v) (hyu : (2:ℝ)^j < dist y u)
    (huv : (2:ℝ)^j ≤ dist u v)
    (hB : let ν := XY.freeState β
          amplitude ν (2^i) * axial ν (2^j) ≤
            M * amplitude ν (2^(j+1)) * Packing.density β i)
    (h : ∀ z o w z' : Site, o ∈ tile (2^(j+1)) z → w-o ∉ box (2^(j+1)/2) →
      128*2^(j+1) ≤ rad (z'-z) →
      fourPoint (XY.freeState β) o o w z' ≤
        A * amplitude (XY.freeState β) (2^(j+1)) * guide β z z') :
    Dipole.mixed (XY.freeState β) x y u v ≤
      ((2*M^2+(A*pointDecayConstant)^2)/d) *
        amplitude (XY.freeState β) (2^(j+1))^2 * Packing.density β i := by
  let ν := XY.freeState β
  let b := amplitude ν (2^(j+1))
  let B := amplitude ν (2^i)
  let U := Packing.density β i
  let a := axial ν (2^j)
  have hb := in_band β.property
  have hν : Active ν := Active.band β
  have h₁ : 2^(j+1) ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) hij
  have h₂ : 2^j ≤ (2:ℕ)^i := Nat.pow_le_pow_right (by decide) (by omega)
  have h₃ : (↑(2^j:ℕ):ℝ) ≤ dist x y := by rw [hxy]; exact_mod_cast (show 2^j ≤ (168:ℕ)*2^i by omega)
  have h₄ : (↑(2^i:ℕ):ℝ) ≤ dist x y := by rw [hxy]; exact_mod_cast (show 2^i ≤ (168:ℕ)*2^i by omega)
  have hl : d * U ≤ twoPoint ν (x-y) := hD _ (mem_box_norm.mpr (by rw [← dist_eq_norm,hxy]))
  have ha : Charge.kernel ν (x-y) ≤ B^2 := by
    unfold B amplitude
    rw [Real.sq_sqrt (show 0 ≤ Charge.axial ν _ from (hν.kernel_pos _).le)]
    exact Return.Label.charge hν h₄
  have hg : fourPoint ν x u y v ≤ 2*a^2 := by
    refine (Return.Label.point_upper hν x u y v).trans ?_
    rw [two_mul,sq]
    have hh : 0 ≤ a := hν.axial_nonneg _
    refine add_le_add (mul_le_mul (Return.Label.magnetic hν ?_)
      (Return.Label.magnetic hν ?_) (hν.twoPoint_nonneg _) hh)
      (mul_le_mul (Return.Label.magnetic hν ?_) (Return.Label.magnetic hν ?_)
      (hν.twoPoint_nonneg _) hh)
    · rwa [Dipole.Label.Far,dist_comm]
    · rw [Dipole.Label.Far,dist_comm]
      simpa only [Nat.cast_pow,Nat.cast_two] using huv
    · rw [Dipole.Label.Far,dist_comm]
      simpa only [Nat.cast_pow,Nat.cast_two] using hxv.le
    · rw [Dipole.Label.Far]
      simpa only [Nat.cast_pow,Nat.cast_two] using hyu.le
  have hf (o w z : Site) (h₀ : (2:ℝ)^j < dist o w)
      (h₁' : dist o z = (↑(168*2^i:ℕ):ℝ)) :
      fourPoint ν o o z w ≤ A*pointDecayConstant * b * U := by
    have hm : o ∈ tile (2^(j+1)) o := mem_tile.mpr (by
      rw [sub_self,mem_box_norm,norm_zero]
      exact Nat.cast_nonneg _)
    have hn : w-o ∉ box (2^(j+1)/2) := by
      rw [pow_succ,Nat.mul_div_cancel _ (by decide : (0:ℕ) < 2),mem_box_norm,
        ← dist_eq_norm,dist_comm]
      simpa only [Nat.cast_pow,Nat.cast_two,not_le] using h₀
    have hrad : 128*2^(j+1) ≤ rad (z-o) := by
      have ha' := mem_box_norm.mp (mem_box_iff.mpr (le_refl (rad (z-o))))
      rw [← dist_eq_norm,dist_comm,h₁'] at ha'
      have hz' : 168*2^i ≤ rad (z-o) := Nat.cast_le.mp ha'
      omega
    rw [fourPoint_comm_right]
    refine (h o o w z hm hn hrad).trans ?_
    have hb' : 0 < b := hν.amplitude_pos _
    exact (mul_le_mul_of_nonneg_left (guide_upper β h₁') (mul_pos hA hb').le).trans_eq (by
      unfold b U ν
      ring)
  have ht := Return.Label.six_upper hν x y u v
  refine cost (Packing.density_pos hb i) hd (hν.amplitude_pos _) hl
    (mul_pos hA pointDecayConstant_pos) hB
    (mul_nonneg (hν.amplitude_pos _).le (hν.axial_nonneg _)) (ht.trans ?_)
  have hfv := hf x v y hxv hxy
  exact add_le_add (mul_le_mul ha hg (fourPoint_nonneg hb.1.le ..) (sq_nonneg _))
    (mul_le_mul hfv (hf y u x hyu ((dist_comm y x).trans hxy))
      (fourPoint_nonneg hb.1.le ..) ((fourPoint_nonneg hb.1.le ..).trans hfv))

theorem echo_bound {A M d : ℝ} (hij : j+1 ≤ i) (hd : 0 < d) (hA : 0 < A)
    (hD : ∀ z ∈ box (168*2^i), d * Packing.density β i ≤ spinTwoPoint (XY.freeState β) z)
    (hB : let ν := XY.freeState β
          amplitude ν (2^i) * axial ν (2^j) ≤
            M * amplitude ν (2^(j+1)) * Packing.density β i)
    (h : ∀ z o w z' : Site, o ∈ tile (2^(j+1)) z → w-o ∉ box (2^(j+1)/2) →
      128*2^(j+1) ≤ rad (z'-z) →
      fourPoint (XY.freeState β) o o w z' ≤
        A * amplitude (XY.freeState β) (2^(j+1)) * guide β z z')
    (n : Normal) (hk : k.natAbs = 21*(8*2^i)) {v : Site} (hv : v ∈ box (6*2^i))
    (ht : v ∉ box (2^j)) :
    echo (XY.freeState β) n k (signal 0 v) ≤
      ((2*M^2+(A*pointDecayConstant)^2)/d) *
        amplitude (XY.freeState β) (2^(j+1))^2 * Packing.density β i := by
  have hxy := radius n hk
  have hv' : (2:ℝ)^j < dist 0 v := by
    rw [dist_zero_left]
    simpa only [mem_box_norm,Nat.cast_pow,Nat.cast_two,not_le] using ht
  have he : (2:ℝ)^j ≤ dist v (n.mirror k v) := by
    have h₀ := dist_triangle 0 v (n.mirror k v)
    have h₁ := dist_triangle 0 (n.mirror k v) (n.mirror k 0)
    rw [hxy,(n.mirror_isometry k).dist_eq,dist_zero_right] at h₁
    have h₂ := mem_box_norm.mp hv
    have h₃ := pow_le_pow_right₀ (show (1:ℝ) ≤ 2 from one_le_two) (show j ≤ i by omega)
    simp only [dist_zero_left] at h₀ h₁
    push_cast at h₁ h₂
    linarith only [h₀,h₁,h₂,h₃,show 0 < (2:ℝ)^i by positivity]
  rw [echo_eq]
  exact step hij hd hA hD ((dist_comm _ _).trans hxy)
    (by rw [(n.mirror_isometry k).dist_eq]; exact hv') hv' he hB h

end Exterior
end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Weak
