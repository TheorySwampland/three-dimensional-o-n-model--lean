module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy.Sequence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! The initial energy is charged at radius nine. Subsequent changes
occur only across multiples of three. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy

open MeasureTheory StatisticalMechanics NonGaussian Carrier
open Stress.Fixed.Construction.Mesh.Root
open Block (region index tile)
open Stress.Fixed (IsBoundedObservable)
open Recovery.Letter (Sensor Word)
local notation "Ω" => SpinConfiguration 2
open scoped Classical ENNReal ProbabilityTheory
open Filter
open Real (exp)
open Finset
variable {A ι : Type} [Fintype A] {Y : ι → Type} [∀ i, MeasurableSpace (Y i)]
    {l : Filter ι} {e : ∀ i, Experiment A (Y i)}
    {k : ℕ} {D d H C a : ℝ}

structure Radii (l : Filter ι) (e : ∀ i, Experiment A (Y i)) (k : ℕ) (a H D : ℝ) : Prop where
  early : ∀ i v r, r < 9 → (e i).energy v r = 0
  constant : ∀ i v r, 9 ≤ r → (e i).energy v r = (e i).energy v (3*(r/3))
  initial : ∀ v, ∀ᶠ i in l, lpNorm ((e i).energy v 9) k (e i).μ.toMeasure ≤ H
  step : ∀ v ℓ, 3 ≤ ℓ → ∀ᶠ i in l,
    lpNorm ((e i).energy v (3*(ℓ+1)) - (e i).energy v (3*ℓ)) k (e i).μ.toMeasure ≤
      D * exp (-(a*(ℓ+1:ℕ)))

theorem Radii.steps (h : Radii l e k a H D) (ha : 0 < a) (hH : 0 ≤ H) (hD : 0 ≤ D) :
    Steps l e k (a/3) (H*exp (a/3*8)+D) := by
  intro v r
  by_cases he : r = 8
  · subst r
    filter_upwards [h.initial v] with i hi
    rw [h.early i v 8 (by decide),sub_zero,Nat.cast_ofNat]
    refine hi.trans ?_
    rw [add_mul,mul_assoc,← Real.exp_add,add_neg_cancel,Real.exp_zero,mul_one]
    exact le_add_of_nonneg_right (by positivity)
  by_cases hl : r < 8
  · refine .of_forall fun i => ?_
    rw [h.early i v r (by omega),h.early i v _ (by omega),sub_zero,lpNorm_zero]
    positivity
  have hr : 9 ≤ r := by omega
  by_cases hb : (r+1)/3 = r/3
  · refine .of_forall fun i => ?_
    rw [h.constant i v r hr,h.constant i v (r+1) (by omega),hb,sub_self,lpNorm_zero]
    positivity
  filter_upwards [h.step v (r/3) (by omega)] with i hi
  rw [h.constant i v r hr,show r+1 = 3*(r/3+1) by omega]
  refine hi.trans (mul_le_mul (le_add_of_nonneg_left (by positivity)) (Real.exp_le_exp.mpr
    (neg_le_neg ?_)) (Real.exp_pos _).le (by positivity))
  have hc : (r:ℝ) ≤ 3*((r/3+1:ℕ):ℝ) := by exact_mod_cast (show r ≤ 3*(r/3+1) by omega)
  linarith only [mul_le_mul_of_nonneg_left hc ha.le]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Seed.Energy
end
