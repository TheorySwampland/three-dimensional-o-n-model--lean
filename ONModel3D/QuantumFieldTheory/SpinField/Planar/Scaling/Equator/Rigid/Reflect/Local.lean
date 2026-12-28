module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect.Geometry
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.ConformalFieldTheory.Ward.Axis
import UniqueCFT.Conformal.Flow
import Mathlib.Tactic.Ring

/-! An inversion law on one patch gives the infinitesimal equation
on the inverted patch. We only translate between the two inversions.
In particular there is no prior dilation assumption. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect

open FirstZero.Ball (Away)
open QFTInfra.Foundation Filter UniqueCFT
open UniqueCFT.Kelvin (positions positions_twice inv_bijective)
open ConformalFieldTheory.Ward (Germ)
open scoped Topology

variable {n : ℕ} {x : Config 2 n} {Δ : ℝ} {S : Config 2 n → ℝ}

def Local (Δ : ℝ) (S : Config 2 n → ℝ) : Prop :=
  ∃ x : Config 2 n, Function.Injective x ∧ Away x ∧
    ∀ᶠ y in 𝓝 x, S (positions y) = FirstZero.Ball.weight Δ y * S y

theorem injective (hx : Function.Injective x) : Function.Injective (positions x) :=
  inv_bijective.1.comp hx

theorem away (hx : Away x) : Away (positions x) :=
  fun i h => hx i (Kelvin.inv_eq_zero.mp h)

theorem near (hx : Away x) : ∀ᶠ y in 𝓝 x, Away y :=
  eventually_all.mpr fun i => ((continuous_apply i).tendsto x).eventually
    (eventually_ne_nhds (hx i))

private theorem special (ht : ∀ y, Function.Injective y → ∀ b : Point 2,
    S (fun i => y i + b) = S y) (hx : Function.Injective x) (ha : Away x)
    (hi : ∀ᶠ y in 𝓝 (positions x), S (positions y) = FirstZero.Ball.weight Δ y * S y) (b : Point 2) :
    ∀ᶠ t : ℝ in 𝓝 0,
      S (fun i => specialMap (t • b) (x i)) =
        (∏ i, specialDenom (t • b) (x i) ^ Δ) * S x := by
  have he : S (positions x) = FirstZero.Ball.weight Δ x * S x := by
    have h := hi.self_of_nhds
    rw [positions_twice] at h
    rw [h, ← mul_assoc, mul_comm (FirstZero.Ball.weight Δ x), cancel ha, one_mul]
  have hc : Continuous (fun t : ℝ => fun i => positions x i - t • b) := by fun_prop
  have hv : Tendsto (fun t : ℝ => fun i => positions x i - t • b) (𝓝 0) (𝓝 (positions x)) := by
    simpa only [zero_smul, sub_zero] using hc.tendsto 0
  filter_upwards [hv.eventually hi] with t h
  have hm : (fun i => specialMap (t • b) (x i)) =
      positions (fun i => positions x i - t • b) := funext fun i => transform (ha i) _
  rw [hm, h, ← product ha _ Δ, mul_assoc, ← he]
  simpa only [sub_eq_add_neg] using congrArg (FirstZero.Ball.weight Δ (fun i => positions x i - t • b) * ·)
    (ht _ (injective hx) (-(t • b)))

private theorem variation (hs : DifferentiableAt ℝ S x)
    (h : ∀ b : Point 2, ∀ᶠ t : ℝ in 𝓝 0,
      S (fun i => specialMap (t • b) (x i)) =
        (∏ i, specialDenom (t • b) (x i) ^ Δ) * S x) :
    timeWardOperator Δ S x = 0 := by
  let b : Point 2 := Pi.single 0 1
  have hd (z : Point 2) : specialDenom ((0 : ℝ) • b) z = 1 := by
    simp [specialDenom, sqLength]
  have hm (z : Point 2) : specialMap ((0 : ℝ) • b) z = z := by
    rw [specialMap, hd, inv_one, one_smul, zero_smul, smul_zero, sub_zero]
  have hp (i) : 0 < specialDenom ((0 : ℝ) • b) (x i) := by rw [hd]; exact one_pos
  let y := fun t : ℝ => fun i => specialMap (t • b) (x i)
  have hy : HasDerivAt y (timeWardVelocity x) 0 := by
    refine hasDerivAt_pi.mpr fun i => ?_
    simpa only [hm] using! hasDerivAt_specialMap (hp i)
  have hz : y 0 = x := funext fun _ => hm _
  have hs' : HasFDerivAt S (fderiv ℝ S x) (y 0) := by rw [hz]; exact hs.hasFDerivAt
  have hw := (hasDerivAt_specialWeight_prod (-Δ) hp).mul_const (S x)
  simp only [neg_neg, hd, hm, Real.one_rpow, Finset.prod_const_one, mul_one] at hw
  have he := (hs'.comp_hasDerivAt 0 hy).unique (hw.congr_of_eventuallyEq (h b))
  rw [timeWardOperator, he]
  simp only [b, single_dotProduct, one_mul]
  ring

theorem Local.germ (hi : Local Δ S)
    (hs : ∀ x, Function.Injective x → DifferentiableAt ℝ S x)
    (ht : ∀ y, Function.Injective y → ∀ b : Point 2, S (fun i => y i + b) = S y) :
    Germ Δ S := by
  obtain ⟨x, hx, ha, h⟩ := hi
  have hi := injective hx
  have hz := away ha
  have hp := (Kelvin.hasFDerivAt_positions hz).continuousAt.tendsto
  rw [positions_twice] at hp
  refine ⟨positions x, hi, ?_⟩
  filter_upwards [(isOpen_distinct_config n).eventually_mem hi, near hz,
    hp.eventually h.eventually_nhds] with y hy h₁ h₂
  exact variation (hs y hy) (special ht hy h₁ h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Reflect
end
