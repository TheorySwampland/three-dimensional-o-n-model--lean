module

public import ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential.Line
import ONModel3D.StatisticalMechanics.FixedCenter.Five.Matrix.Diagonal
import Mathlib.Tactic.Positivity

/-! The rare ratio in one coordinate, integrated over the other shares.
The squared diagonal deficit is charged only where the cost curvature is one. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential

open MeasureTheory Set Transport
open Slope (density look)
open Split (Box Weight law)

variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ι → ℝ}
  {ν : Measure (ι → ℝ)} {π : Measure ((ι → ℝ) × (ι → ℝ))}
  {p q : (ι → ℝ) → ℝ} {L H : (ι → ℝ) → (ι → ℝ)} {c : ℝ → ℝ} {h C L₀ : ℝ}

local notation "E" => (ι → ℝ)
local notation "U" => Icc (0 : ℝ) 1

theorem integrable_target_shortfall (h : ℝ) (hd : Box d) (hp : Weight d p)
    (hπ : IsPlan (law d p) ν π) (hr : Regular (Icc 0 d) c π) (hc : Smooth c) (i : ι) :
    Integrable (fun x => shortfall h (x i) (jac (Transport.target π) x i i)) (law d p) := by
  have := hp.prob hd
  refine (integrable_const (1:ℝ)).mono'
    (measurable_shortfall h (measurable_pi_apply i) (measurable_diag _ i)).aestronglyMeasurable ?_
  filter_upwards [hr.ae_target hπ hr.ae] with x hx
  rw [Real.norm_eq_abs, abs_of_nonneg (shortfall_nonneg _ _ _)]
  exact shortfall_le _ _ (Linear.diag_pos (fun _ => hc.pos _) hx.2.2.2.2.2 i).le

theorem ae_shortfall_le (hq : HasDensity (Icc 0 d) q ν) (hπ : IsPlan (law d p) ν π)
    (hord : ∀ᵐ z ∂π, z.2 ≤ z.1) (hr : Regular (Icc 0 d) c π) (hc : Smooth c)
    (hflat : ∀ t ∈ Icc 0 h, deriv (deriv c) t = 1) :
    ∀ᵐ z ∂π, ∀ i, shortfall h (z.1 i) (jac (Transport.target π) z.1 i i) ≤ charge c π z i := by
  filter_upwards [hπ.ae_snd (hq.ae_mem measurableSet_Icc), hord, ae_charge_lower hc hr,
    ae_charge_nonneg hc hr] with z hz hz' hlo hnn
  intro i
  rw [shortfall]
  split
  · rename_i h
    have h1 : Transport.weight c z i = 1 :=
      hflat _ ⟨sub_nonneg.mpr (hz' i), (sub_le_self _ (hz.1 i)).trans h⟩
    simpa only [h1, one_mul] using hlo i
  · exact hnn i

theorem conditional_ratio (hd : Box d) (hp : Weight d p)
    (hπ : IsPlan (law d p) ν π) (hr : Regular (Icc 0 d) c π) (hc : Smooth c)
    (hh : 0 < h) (i : ι) (hC : 0 ≤ C) {l r : E → ℝ}
    (hl : ∀ x ∈ Icc 0 d, 0 ≤ l x) (hr' : ∀ x ∈ Icc 0 d, 0 ≤ r x)
    (hli : Integrable l (law d p)) (hri : Integrable r (law d p))
    (hb : ∀ x ∈ Icc 0 d, ∀ v ∈ U, ∀ w ∈ U, density d p x i v ≤
      C * (density d p x i w + l x * v + r x)) :
    (∫ x, small h (x i) (Transport.target π x i) ∂law d p) ≤
      4 * C * (∫ x, shortfall h (x i) (jac (Transport.target π) x i i) ∂law d p) +
        C * ∫ x, l x * min 1 (h / d i) ^ 2 + r x ∂law d p := by
  have := hp.prob hd
  have ha := ae_line_derivative hd hp i (ae_target_derivative hπ hr)
  let A (x : E) := small h (x i) (Transport.target π x i)
  let B (x : E) := shortfall h (x i) (jac (Transport.target π) x i i)
  have hA : Integrable A (law d p) := integrable_small h (measurable_pi_apply i)
    ((measurable_pi_apply i).comp hr.target.measurable)
  have hB : Integrable B (law d p) := integrable_target_shortfall h hd hp hπ hr hc i
  have hD : Integrable (fun x => l x * min 1 (h / d i) ^ 2 + r x) (law d p) :=
    (hli.mul_const _).add hri
  have h1 : (∫ x, look d p x i A ∂law d p) ≤
      ∫ x, 4 * C * look d p x i B + C * (l x * min 1 (h / d i) ^ 2 + r x) ∂law d p := by
    refine integral_mono_ae (integrable_look hd hp i hA)
      (((integrable_look hd hp i hB).const_mul _).add (hD.const_mul _)) ?_
    filter_upwards [(hp.hasDensity hd).ae_mem measurableSet_Icc, ha] with x hx hx'
    exact line_ratio hd hp hr.target hh i hx hx' hC (hl x hx) (hr' x hx) (hb x hx)
  rw [integral_add ((integrable_look hd hp i hB).const_mul _) (hD.const_mul _),
    integral_const_mul, integral_const_mul, integral_look hd hp i hA, integral_look hd hp i hB] at h1
  exact h1

end QFTModel.ONModel3D.StatisticalMechanics.FixedCenter.Five.Differential
end
