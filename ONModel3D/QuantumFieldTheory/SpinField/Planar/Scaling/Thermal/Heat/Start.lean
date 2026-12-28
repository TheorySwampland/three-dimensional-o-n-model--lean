module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local
import ONModel3D.QuantumFieldTheory.SpinField.OrderedPhase.Flat.Radial

/-! The case of a single local pair in the signed-word hierarchy.
Changing from the order used in the smearing integral to the order
used in the hierarchy leaves the point response unchanged. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel

open Critical Collision Filter MeasureTheory NonGaussian
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge readCharge_inv)
open Critical.Interaction (radius)
open QFTInfra.Foundation (Point)
open Stress (position)
open Reheat (kernel profile)
open scoped Topology

private theorem pair_word (p q : Pair) :
    Sign.charge (Sign.neutral 1) (Sign.tail (sites q p)) = word p := by
  change Sign.charge (Sign.append true (Sign.neutral 0)) (Sign.tail (sites q p)) = _
  rw [Sign.charge_positive]
  have h₀ (x : Fin 0 → Site) : Sign.charge (n := 0) (Sign.neutral 0) x = 1 := by
    simp [Sign.charge]
  rw [h₀, mul_one]
  rfl

private theorem swap_row (ν : State) (z : UnitFn) (a r s : Spacing) (u : Shape) :
    let x := row a s r u.swap
    value ν z a r s u =
      ((z a).val ^ 4 * readCharge ν (Sign.charge (Sign.append true (Sign.neutral 1)) x) +
       (z a).val ^ 4 * readCharge ν (Sign.charge (Sign.append false (Sign.neutral 1)) x))/2 -
      external ν z a s u.2 *
        ((z a).val ^ 2 * readCharge ν (Sign.charge (Sign.neutral 1) (Sign.tail x))) := by
  intro x
  let p := index (mesh a r) u.1
  let q := index (mesh a s) u.2
  have he : Sign.charge (Sign.neutral 1) (Sign.tail x) = word p := pair_word p q
  have hw : word (x 0, x 1) = word q := rfl
  rw [value, covariance_eq, mark, Sign.charge_positive, Sign.charge_negative, hw, he,
    ← readCharge_inv ν (word p / word q), inv_div, external]
  unfold p q
  ring

variable {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
  {β : ℕ → ℝ} {P : FieldLaw 2} {r s : Spacing} {u : Shape}

theorem normalized_first (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (hr : ∀ x : Point 2, x ≠ 0 → kernel P x = profile P (radius x))
    (hg : Relative (profile P)) (hi : Function.Injective (table r s u))
    (hw : Function.Injective (table s r u.swap)) :
    let y := table s r u.swap
    normalized P r s u =
      Sign.product P (Sign.neutral 1) y / profile P (radius (y 0 - y 1)) -
        Sign.cosine P (Sign.neutral 1) (Sign.tail y) := by
  intro y
  let x (k : ℕ) := row (a k) s r u.swap
  have hx : Tendsto (fun k => position (a k) ∘ x k) atTop (𝓝 y) :=
    row_limit ha s r (v := fun _ => u.swap) tendsto_const_nhds
  have ht : Tendsto (fun k => position (a k) ∘ Sign.tail (x k)) atTop (𝓝 (Sign.tail y)) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mp hx i.succ.succ
  have h₁ := Sign.moving (x := x) hν hS hp ha hb h (Sign.append true (Sign.neutral 1)) hw hx
  have h₂ := Sign.moving (x := x) hν hS hp ha hb h (Sign.append false (Sign.neutral 1)) hw hx
  have h₃ := Sign.moving (x := fun k => Sign.tail (x k)) hν hS hp ha hb h
    (Sign.neutral 1) (Sign.tail_injective hw) ht
  have hm := tendsto_external hν hS hp ha hb h s (outer_ne hi)
    (v := fun _ => u.2) tendsto_const_nhds
  have hc : Tendsto (fun k => value (XY.freeState (β k)) (probeUnit ν S p) (a k) r s u)
      atTop (𝓝 (Sign.product P (Sign.neutral 1) y -
        kernel P (s.val • (u.2.1 - u.2.2)) * Sign.cosine P (Sign.neutral 1) (Sign.tail y))) :=
    (((h₁.add h₂).div_const 2).sub (hm.mul h₃)).congr fun _ => (swap_row _ _ _ _ _ _).symm
  have he := tendsto_nhds_unique
    (tendsto_value hν hS hp ha hb h hi (v := fun _ => u) tendsto_const_nhds) hc
  have hn := smul_ne_zero s.property.ne' (sub_ne_zero.mpr (outer_ne hi))
  have hy : y 0 - y 1 = s.val • (u.2.1 - u.2.2) := (smul_sub _ _ _).symm
  have hd : radius (s.val • (u.2.1 - u.2.2)) = s.val * separation u :=
    OrderedPhase.Flat.radius_smul s.property.le _
  have hpos := hg.positive _ (radius_pos hn)
  rw [normalized, he, hy, hr _ hn, ← hd, sub_div, mul_div_cancel_left₀ _ hpos.ne']

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Kernel
