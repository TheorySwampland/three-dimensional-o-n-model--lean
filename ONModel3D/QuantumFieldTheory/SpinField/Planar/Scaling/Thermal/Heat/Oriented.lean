module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Opposite
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Length.Cut

/-! Same-temperature positive readings and their opposite-orientation
comparison in the limit. The first two slots of the new word form an
ordinary opposite-charge pair. -/

public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign

open Critical Collision Filter MeasureTheory NonGaussian QFTInfra.Foundation
open StatisticalMechanics.PhaseDiagram XY
open NonGaussian.Bridge.Arm (readCharge readCharge_inv freeState_dipole)
open Stress (position)
open Reheat (kernel)
open scoped Topology

variable {n : ℕ} {ν : State} {S : LatticeFamily} {p : RealTest} {a : ℕ → Spacing}
    {β : ℕ → ℝ} {T : ℕ → ℝ} {t : ℝ} {ℓ : ℕ → ℕ} {P Q : FieldLaw 2}

theorem grid (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (s : Fin n → Bool) {y : Config 2 n} (hi : Function.Injective y) :
    Tendsto (fun k => (probeUnit ν S p (a k)).val ^ n *
      readCharge (XY.freeState (β k)) (charge s (Collision.cell (a k) ∘ y)))
      atTop (𝓝 (cosine P s y)) :=
  moving (x := fun k => Collision.cell (a k) ∘ y) hν hS hp ha hb h s hi
    (tendsto_pi_nhds.mpr fun i => (tendsto_rounded (y i)).comp (Ratio.tendsto_atBot_of_vanishing ha))

theorem nonneg (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0)
    (h : HeatedLimit ν S p T t ℓ Q P) (hT : Tendsto T atTop atTop) (ht : 0 ≤ t)
    (s : Fin n → Bool) {y : Config 2 n} (hi : Function.Injective y) :
    0 ≤ cosine P s y := by
  have hb := (Reheat.eventually_band hT ht h.strict.tendsto_atTop).mono fun _ h' =>
    Length.in_band h'
  refine ge_of_tendsto (grid hν hS hp (vanishing_reciprocal h.strict h.pos) hb h.heated s hi) ?_
  filter_upwards [hb] with k hk
  exact mul_nonneg (pow_nonneg (probeUnit _ _ _ _).property.le _)
    ((NonGaussian.Dipole.local_charge _).nonneg hk.1.le)

theorem tail_injective {y : Config 2 (n+2)} (hi : Function.Injective y) :
    Function.Injective (tail y) :=
  fun _ _ he => Fin.succ_injective _ (Fin.succ_injective _ (hi he))

theorem head_ne {y : Config 2 (n+2)} (hi : Function.Injective y) : y 0 ≠ y 1 :=
  hi.ne (by simp)

theorem opposite (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hp : p ≠ 0) (ha : Vanishing a) (hb : ∀ᶠ i in atTop, β i ∈ Set.Ioc 0 betaChi)
    (h : HasFieldLimit atTop (fun i => law (XY.freeState (β i)) S (probeUnit ν S p) (a i)) P)
    (s : Fin n → Bool) {y : Config 2 (n+2)} (hi : Function.Injective y) :
    kernel P (y 0 - y 1) ^ 2 * cosine P s (tail y) ^ 2 ≤
      cosine P (append true s) y * cosine P (append false s) y := by
  let x (k : ℕ) := Collision.cell (a k) ∘ y
  have hd : Tendsto (fun k => position (a k) (x k 0 - x k 1)) atTop (𝓝 (y 0 - y 1)) := by
    have hx (i : Fin (n+2)) : Tendsto (fun k => position (a k) (x k i)) atTop (𝓝 (y i)) :=
      (tendsto_rounded _).comp (Ratio.tendsto_atBot_of_vanishing ha)
    refine ((hx 0).sub (hx 1)).congr fun k => ?_
    funext j
    simp only [position, Pi.sub_apply, Int.cast_sub, mul_sub]
  have hd' := Reheat.tendsto_kernel hν hS hp ha hb h (sub_ne_zero.mpr (head_ne hi)) hd
  refine le_of_tendsto_of_tendsto ((hd'.pow 2).mul
    ((grid hν hS hp ha hb h s (tail_injective hi)).pow 2))
    ((grid hν hS hp ha hb h (append true s) hi).mul
      (grid hν hS hp ha hb h (append false s) hi)) ?_
  filter_upwards [hb] with k hk
  have hh := pair_scaled hk.1.le (probeUnit ν S p (a k)).val s (x k)
  rw [← readCharge_inv, Kernel.word, inv_div, freeState_dipole hk.1.le] at hh
  exact hh

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Sign
