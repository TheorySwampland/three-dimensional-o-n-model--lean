module

public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Completion
public import ONModel3D.StatisticalMechanics.Cylinder.Ghost.Square
public import ONModel3D.StatisticalMechanics.Cylinder.Sign.Gram
import Mathlib.Tactic

/-! The weighted square controls all the radial costs. The mixed Hessian
terms give the exact edge cost, and the remaining Hessian squares are nonnegative. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost

open FixedCenter.Large
open MeasureTheory MvPolynomial
open Projection (Poly ev visible outside mem_outside ev_mul ev_C evC evC_apply)
open FixedCenter.Large.Sign (Blind blind_ev grad grad_visible bend height gain hidden
  hiddenC reading totalL totalL_mono)
open QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Sign (interaction interaction_symm
  interaction_nonneg mass first entry m M mass_pos entry_nonneg m_nonneg M_nonneg M_comm entry_comm
  continuous_first continuous_mass continuous_entry axis gram)

variable {N : ℕ+} {T : Type} [AddCommGroup T] [Fintype T] [DecidableEq T]
  {β h : ℝ} {p : Site →+ T} {ψ : Poly T N}

def localMass (N : ℕ+) (β : ℝ) (p : Site →+ T) (h : ℝ) : C(T → Spin N, ℝ) :=
  hiddenC 0 (mass (interaction β p) (fun _ => h)) continuous_mass

theorem weighted_le (hβ : 0 ≤ β) (hh : 0 ≤ h) (p : Site →+ T) (hψ : ψ ∈ visible T 0 0) :
    totalL (potential N β p) (fees β p h ψ * localMass N β p h) ≤
      totalL (potential N β p) (fluxC 0 (full N β p h) ψ ^ 2 * localMass N β p h) := by
  let a : Fin N := 0
  let V := potential N β p
  let A := interaction β p
  let c := fun _ : T => h
  have hs := interaction_symm β p
  have hA := interaction_nonneg hβ p
  have hc : ∀ i, 0 ≤ c i := fun _ => hh
  have hV := visible_potential N β p
  let w := grad ψ
  let Z := hiddenC (I := T) a (mass A c) continuous_mass
  let n (i : T) := hiddenC a (first A c i) (continuous_first i)
  let E (i j : T) := hiddenC a (entry A c i j) (continuous_entry i j)
  let H := height a c w
  let g := gain a A V w
  have rM (p : Poly T N) : reading a V (mass A c) p = totalL V (evC p * Z) := rfl
  have rF (i : T) (p : Poly T N) : reading a V (first A c i) p = totalL V (evC p * n i) := rfl
  have rE (i j : T) (p : Poly T N) : reading a V (entry A c i j) p = totalL V (evC p * E i j) := rfl
  let L : C(T → Spin N, ℝ) := evC (H * H) * Z - ∑ j, evC (H * g j) * n j -
    ∑ j, (evC (g j * H) * n j - ∑ i, evC (g j * g i) * E i j)
  let R : C(T → Spin N, ℝ) := ∑ i, ∑ k ∈ outside a a, (c i • (evC (w i k * w i k) * n i) +
    ∑ j, (A j i • (evC (w i k * w i k) * E i j) - evC (bend a V w i j k) * E i j) +
      ∑ j, ∑ l ∈ outside a a, evC (pderiv (i, k) (w j l) * pderiv (i, k) (w j l)) * E j i)
  have hid : totalL V L = totalL V R := by
    have hid := square_identity (a := a) (A := A) (V := V) (c := c) hs hV hψ
    simp only [rM, rF, rE] at hid
    simpa only [L, R, map_sub, map_sum, map_add, map_smul, smul_eq_mul] using hid
  refine (totalL_mono V (G := R) fun σ => ?_).trans (hid.symm.le.trans (totalL_mono V fun σ => ?_))
  · let x := axis σ
    change (∑ k ∈ outside a a, cost β p h ψ k σ) * mass A c x ≤ R σ
    simp only [R, ContinuousMap.sum_apply, ContinuousMap.smul_apply, ContinuousMap.mul_apply,
      ContinuousMap.add_apply, ContinuousMap.sub_apply, evC_apply, ev_mul, smul_eq_mul]
    rw [Finset.sum_mul, Finset.sum_comm (s := Finset.univ) (t := outside a a)]
    refine Finset.sum_le_sum fun k hk => ?_
    let u : T → ℝ := fun i => ev (w i k) σ
    change Radial.energy β h p (m A c x) (M A c x) u * mass A c x ≤ _
    rw [weighted_cost]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_add_of_le_of_nonneg ?_ (Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun l _ =>
      mul_nonneg (mul_self_nonneg _) (entry_nonneg hs hA hc j i x))
    refine le_of_eq (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun j _ => ?_))
    have hb : bend a V w i j k = w i k * (w j k * C (A j i)) := bend_layers hs hk w i j
    rw [hb, ev_mul, ev_mul, ev_C]
    rfl
  · let x := axis σ
    simp only [L, ContinuousMap.sum_apply, ContinuousMap.mul_apply, ContinuousMap.sub_apply,
      ContinuousMap.pow_apply, evC_apply, ev_mul, fluxC_full β p h hψ]
    exact complete (mass_pos (A := A) (c := c) x) (ev H σ)
      (fun i => first A c i x) (fun i => ev (g i) σ) (fun i j => entry A c i j x)
      (gram hs hA hc x _)

end QFTModel.ONModel3D.StatisticalMechanics.Cylinder.Ghost
end
