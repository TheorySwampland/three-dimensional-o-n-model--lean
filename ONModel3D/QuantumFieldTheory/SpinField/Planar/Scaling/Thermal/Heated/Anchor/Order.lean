module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor.Single
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Origin.Scale
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Unit.Positive

/-! Compare an arbitrary positive dose to the one tested dose.
The new critical mesh is fixed before extracting any heated law.
The signs are unrestricted and all charges present in the comparison
occupy exactly the same lattice sites. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor

open Critical Collision Filter Heat NonGaussian QFTInfra.Foundation
open NonGaussian.Bridge.Arm (readCharge)
open StatisticalMechanics.PhaseDiagram
open Reheat (profile)
open Stress (position)
open scoped Topology

variable {ν : State} {S : LatticeFamily} {p : RealTest} {t q η δ Δ e r : ℝ}
    {u v : ℕ → ℕ} {P Q R : FieldLaw 2} {n : ℕ} {X : Config 2 n}

private theorem order {α β : ℝ} (hα : 0 < α) (hab : α ≤ β)
    (l : Fin n → Bool) (x : Fin n → Site) :
    readCharge (XY.freeState α) (Sign.charge l x) ≤
      readCharge (XY.freeState β) (Sign.charge l x) := by
  have hm := Lattice.monotone (Sign.charge l x) (β := β) (d := 1)
    (sub_nonneg.mpr hab) zero_le_one (by linarith only [hα])
  rwa [mul_one,sub_sub_cancel] at hm

theorem Single.compare (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (hg : Equator.Rigid.Growth ν η)
    (hb : Bond.Recovers ν hS p) (hd : Bond.Detected Q Δ e)
    (ht : 0 < t) (h : HeatedLimit ν S p (Unit.T ν) t u Q P)
    (hs : Reheat.Strict (profile P) δ) (ha : Single h)
    (hq : 0 < q) (h' : HeatedLimit ν S p (Unit.T ν) q v Q R)
    (l : Fin n → Bool) (hX : Function.Injective X) (hr : 0 < r) :
    (q*r^(3-e) < t → Sign.cosine P l X ≤ r ^ (Δ*n) * Sign.cosine R l (r • X)) ∧
    (t < q*r^(3-e) → r ^ (Δ*n) * Sign.cosine R l (r • X) ≤ Sign.cosine P l X) := by
  have hT := hb.tendsto_T hν hp
  obtain ⟨w,hwp,hw,hwv⟩ := rescaled_integer h'.strict.tendsto_atTop hr
  obtain ⟨hc,hb',_,hT'⟩ := hb.moving_units hν hp h'.strict h'.critical hd hr hwp hwv
  obtain ⟨k,hk,hk'⟩ := ha.extract hν hS hp hg hT ht h hs hw hwp hc
  let a (i) := reciprocal (w i) (hwp i)
  have hf : Vanishing a := tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hw)
  let x (i) := Collision.cell (a i) ∘ X
  have hx : Tendsto (fun i => position (a i) ∘ x i) atTop (𝓝 X) :=
    Equator.Magnetic.rounded_limit hf tendsto_const_nhds
  have hβ := (Reheat.eventually_band hT ht.le hw).mono fun _ hi => Length.in_band hi
  have hβ' := (Reheat.eventually_band hT hq.le h'.strict.tendsto_atTop).mono fun _ hi =>
    Length.in_band hi
  have hu := hk.tendsto_atTop
  have h₀ := Sign.grid hν hS hp (hf.comp hu) (hu.eventually hβ) hk'.heated l hX
  have h₁ := (Origin.scale hν hS hp h' hT hq.le hr hwv hwp hb' l hX (x := x) hx).comp hu
  have he (i : ℕ) :
      q * (Unit.T ν (w i) / Unit.T ν (v i)) ≤ t ↔
      temperature betaChi (Unit.T ν) (w i) t ≤ temperature betaChi (Unit.T ν) (v i) q := by
    rw [temperature,temperature,sub_le_sub_iff_left,div_le_div_iff₀ (Unit.T_pos hν (h'.pos i))
      (Unit.T_pos hν (hwp i)),← mul_div_assoc,div_le_iff₀ (Unit.T_pos hν (h'.pos i))]
  constructor
  · intro hlt
    refine le_of_tendsto_of_tendsto h₀ h₁ ?_
    filter_upwards [hu.eventually hβ,hu.eventually ((hT'.const_mul q).eventually_le_const hlt)]
      with i hi hi'
    exact mul_le_mul_of_nonneg_left (order hi.1 ((he _).mp hi') l (x (k i)))
      (pow_nonneg (probeUnit ν S p (a (k i))).property.le _)
  intro hlt
  refine le_of_tendsto_of_tendsto h₁ h₀ ?_
  filter_upwards [hu.eventually hβ',hu.eventually ((hT'.const_mul q).eventually_const_lt hlt)]
    with i hi hi'
  exact mul_le_mul_of_nonneg_left (order hi.1
    (le_of_not_ge (fun hle => hi'.not_ge ((he _).mpr hle))) l (x (k i)))
    (pow_nonneg (probeUnit ν S p (a (k i))).property.le _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Anchor
