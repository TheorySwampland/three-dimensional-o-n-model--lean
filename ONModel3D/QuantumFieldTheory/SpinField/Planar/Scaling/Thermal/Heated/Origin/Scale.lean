module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Rescale
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Local
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Lattice
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive

/-! Scaled magnetic words at the original lattice temperature.
Comparing the very same sites at the dose appropriate to the new
mesh gives a one-sided bound for every charge assignment. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin

open Critical Heat Filter NonGaussian
open QFTInfra.Foundation (Config)
open NonGaussian.Bridge.Arm (readCharge)
open Stress (position)
open scoped Topology

variable {ν : Collision.State} {S : LatticeFamily} {p : RealTest} {u v : ℕ → ℕ}
    {t r Δ e : ℝ} {P Q : FieldLaw 2} {n : ℕ} {X : Config 2 n}

theorem scale (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hT : Tendsto (Unit.T ν) atTop atTop) (ht : 0 ≤ t)
    (hr : 0 < r) (hv : Tendsto (fun i => (v i : ℝ)/u i) atTop (𝓝 r))
    (hvp : ∀ i, 0 < v i)
    (hb : Tendsto (fun i => Bond.b ν S p (v i) / Bond.b ν S p (u i))
      atTop (𝓝 (r ^ (-Δ)))) (l : Fin n → Bool) (hX : Function.Injective X)
    {x : ℕ → Fin n → Site}
    (hx : Tendsto (fun i => position (reciprocal (v i) (hvp i)) ∘ x i) atTop (𝓝 X)) :
    Tendsto (fun i => (probeUnit ν S p (reciprocal (v i) (hvp i))).val ^ n *
      readCharge (Reheat.row (Unit.T ν) t (u i)) (Sign.charge l (x i))) atTop
      (𝓝 (r ^ (Δ*n) * Sign.cosine P l (r • X))) := by
  have hx' : Tendsto (fun i => position (reciprocal (u i) (h.pos i)) ∘ x i)
      atTop (𝓝 (r • X)) := by
    refine (hv.smul hx).congr fun i => ?_
    funext j k
    simp only [Pi.smul_apply,smul_eq_mul,position,reciprocal,Function.comp_apply]
    have hi : 0 < (v i : ℝ) := Nat.cast_pos.mpr (hvp i)
    have hj : 0 < (u i : ℝ) := Nat.cast_pos.mpr (h.pos i)
    field_simp
  have hβ := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ hi =>
    Length.in_band hi
  have hi : Function.Injective (r • X) := fun _ _ he =>
    hX (smul_right_injective _ hr.ne' he)
  have hk := Sign.moving hν hS hp (vanishing_reciprocal h.strict h.pos)
    hβ h.heated l hi hx'
  have hw := hb.inv₀ (Real.rpow_pos_of_pos hr _).ne'
  rw [Real.rpow_neg hr.le,inv_inv] at hw
  rw [Real.rpow_mul_natCast hr.le]
  refine ((hw.pow n).mul hk).congr fun i => ?_
  have hu := (probeUnit ν S p (reciprocal (u i) (h.pos i))).property
  simp only [Bond.b,dite_eq_left (hvp i),dite_eq_left (h.pos i),inv_div_inv,inv_div,
    div_pow,Reheat.row]
  rw [← mul_assoc,div_mul_cancel₀ _ (pow_pos hu _).ne']

theorem contract (hf : Consistent ν S p Q) (hν : IsFreeBoundaryState betaChi ν)
    (hS : IsRawField S) (hp : p ≠ 0) (hb : Bond.Recovers ν hS p)
    (hd : Bond.Detected Q Δ e) (h : HeatedLimit ν S p (Unit.T ν) t u Q P) (ht : 0 < t)
    (l : Fin n → Bool) (hX : Function.Injective X) (hr : 0 < r) (hr' : r ≤ 1) :
    Sign.cosine P l X ≤ r ^ (Δ*n) * Sign.cosine P l (r • X) := by
  rcases hr'.eq_or_lt with rfl | hlt
  · simp
  have hT := hb.tendsto_T hν hp
  have he : 0 < 3-e := by
    have hh := (hd.interval hν hS h.critical).2.2.2.trans_le (min_le_right _ _)
    linarith only [hh]
  obtain ⟨v,hvp,hv,hvu⟩ := rescaled_integer h.strict.tendsto_atTop hr
  obtain ⟨hc,hb',_,hT'⟩ := hb.moving_units hν hp h.strict h.critical hd hr hvp hvu
  have hfield := hf.field hν hS hp hT ht h hv hvp hc
  let a (i) := reciprocal (v i) (hvp i)
  have ha : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hv)
  let x (i) := Collision.cell (a i) ∘ X
  have hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 X) :=
    tendsto_pi_nhds.mpr fun j =>
      (Collision.tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing ha)
  have hβ := (Reheat.eventually_band hT ht.le hv).mono fun _ hi => Length.in_band hi
  have hk := Sign.grid hν hS hp ha hβ hfield l hX
  have hs := scale hν hS hp h hT ht.le hr hvu hvp hb' l hX (x := x) hx
  refine le_of_tendsto_of_tendsto hk hs ?_
  filter_upwards [hβ,hT'.eventually_lt_const (Real.rpow_lt_one hr.le hlt he)] with i hi hsmall
  have hu := Unit.T_pos hν (h.pos i)
  have hv' := Unit.T_pos hν (hvp i)
  have hle := (div_lt_one hu).mp hsmall
  let a₀ := temperature betaChi (Unit.T ν) (v i) t
  let a₁ := temperature betaChi (Unit.T ν) (u i) t
  have horder : a₀ ≤ a₁ := sub_le_sub_left (div_le_div_of_nonneg_left ht.le hv' hle.le) _
  have hp₀ : 0 < a₀ := hi.1
  have hm := Lattice.monotone (Sign.charge l (x i)) (β := a₁) (d := 1) (sub_nonneg.mpr horder) zero_le_one
    (by linarith only [hp₀])
  rw [mul_one,sub_sub_cancel] at hm
  exact mul_le_mul_of_nonneg_left hm (pow_nonneg (probeUnit ν S p (a i)).property.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin
