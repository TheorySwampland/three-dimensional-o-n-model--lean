module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label.Square.Axis

/-! A coordinate reflection compares a double insertion at the origin
to two simple legs. On the left the reflected norm is a charge-two
kernel. On the right both Wick products have the same axial bound. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label

open MeasureTheory StatisticalMechanics StatisticalMechanics.PhaseDiagram
open NonGaussian NonGaussian.Bridge NonGaussian.Dipole
open NonGaussian.Dipole.Reflection (single continuous_single)
open NonGaussian.Threshold (axial)
open NonGaussian.Qualification (amplitude)
open Collision (State)
open QFTInfra.LatticeMaximalCorrelation (Normal axisReflection signedPermutation)

variable {ν : State}

private theorem reflected_leg (hν : Active ν) (i : Fin 3) {p q : Site} {h r : ℕ}
    (hp : (h:ℤ) + r ≤ 2 * p i) (hq : (h:ℤ) + r ≤ 2 * q i) :
    twoPoint ν ((Normal.axis i).mirror h p - q) ≤ axial ν r := by
  refine (hν.magnetic_order.le_axis_coord _ i).trans (hν.magnetic_order.antitone ?_)
  rw [Pi.sub_apply, Normal.axis_mirror, axisReflection, Function.update_self]
  omega

private theorem pair_bound (hν : Active ν) (i : Fin 3) {p q : Site} {h r : ℕ}
    (hp : (h:ℤ) + r ≤ 2 * p i) (hq : (h:ℤ) + r ≤ 2 * q i) :
    mirrorPair ν i h (single p * single q) ≤ 2 * axial ν r ^ 2 := by
  let f := (Normal.axis i).mirror h
  change realPair ν (single p * single q) (single (f p) * single (f q)) ≤ _
  rw [pair_four, two_mul, sq]
  refine (point_upper hν _ _ _ _).trans ?_
  have hn := hν.axial_nonneg r
  exact add_le_add
    (mul_le_mul (reflected_leg hν i hp hp) (reflected_leg hν i hq hq) (hν.twoPoint_nonneg _) hn)
    (mul_le_mul (reflected_leg hν i hq hp) (reflected_leg hν i hp hq) (hν.twoPoint_nonneg _) hn)

private theorem origin_bound (hν : Active ν) (i : Fin 3) (h : ℕ) :
    mirrorPair ν i h (single 0 * single 0) ≤ Charge.axial ν h := by
  let x : Site := (Normal.axis i).mirror h 0
  change realPair ν (single 0 * single 0) (single x * single x) ≤ _
  rw [pair_four, fourPoint_swap]
  have he : fourPoint ν x x 0 0 = Charge.kernel ν x := by
    simp only [fourPoint, Charge.kernel, sq, div_mul_div_comm]
  rw [he]
  refine (hν.kernel_order.le_axis_coord x i).trans (hν.kernel_order.antitone ?_)
  simp [x, Normal.axis_mirror, axisReflection]

theorem mirror_bound (hν : Active ν) (i : Fin 3) {p q : Site} {h r : ℕ}
    (hp : (h:ℤ) + r ≤ 2 * p i) (hq : (h:ℤ) + r ≤ 2 * q i) :
    fourPoint ν 0 0 p q ≤ 2 * amplitude ν h * axial ν r := by
  have h₀ : ({0,0} : Set Site) ⊆ {z | 2 * z i ≤ (h:ℤ)} := by simp
  have h₁ : ({p,q} : Set Site) ⊆ {z | (h:ℤ) ≤ 2 * z i} := by
    rintro z (rfl | (rfl : z = q)) <;> change (h:ℤ) ≤ 2 * z i <;> omega
  have hF := (continuous_single 0).mul (continuous_single 0)
  have hG := (continuous_single p).mul (continuous_single q)
  have hc := hν.reflection_sq_le i le_rfl
    ((Set.finite_singleton 0).insert 0) h₀ ((Set.finite_singleton q).insert p) h₁
    hF (pair_local 0 0) hG (pair_local p q)
  rw [pair_four] at hc
  have hk : 0 ≤ Charge.axial ν h := (hν.kernel_pos _).le
  have hi := hc.trans (mul_le_mul (origin_bound hν i h) (pair_bound hν i hp hq)
    (hν.mirrorPair_nonneg_right i ((Set.finite_singleton q).insert p) h₁ hG (pair_local p q)) hk)
  have hg := hν.axial_nonneg r
  unfold amplitude
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, mul_pow, Real.sq_sqrt hk]
  linarith only [hi, mul_nonneg hk (sq_nonneg (axial ν r))]

theorem fourPoint_neg (hν : Active ν) (p q : Site) :
    fourPoint ν 0 0 (-p) (-q) = fourPoint ν 0 0 p q := by
  have hc := hν.regular.reflection.cubic (Equiv.refl _) (fun _ => -1) (fun _ => Or.inr rfl)
  have he : signedPermutation (Equiv.refl _) (fun _ => -1) = (fun z : Site => -z) := by
    funext z i
    simp [signedPermutation]
  rw [he] at hc
  let F (σ : SpinConfiguration 2) :=
    XY.re (XY.point (σ 0) * XY.point (σ 0) / (XY.point (σ p) * XY.point (σ q)))
  have hf : Continuous F := by unfold F; apply XY.continuous_re.comp; fun_prop
  have hi := integral_map hc.aemeasurable hf.aestronglyMeasurable
  rw [hc.map_eq] at hi
  simpa only [fourPoint, F, Function.comp_apply, neg_zero] using hi.symm

theorem signed_mirror_bound (hν : Active ν) (i : Fin 3) {p q : Site} {h r : ℕ} {s : ℤ}
    (hs : s = 1 ∨ s = -1)
    (hp : (h:ℤ) + r ≤ 2 * (s * p i)) (hq : (h:ℤ) + r ≤ 2 * (s * q i)) :
    fourPoint ν 0 0 p q ≤ 2 * amplitude ν h * axial ν r := by
  rcases hs with rfl | rfl
  · simp only [one_mul] at hp hq
    exact mirror_bound hν i hp hq
  · rw [← fourPoint_neg hν]
    simp only [neg_one_mul] at hp hq
    exact mirror_bound hν i hp hq

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Return.Label
