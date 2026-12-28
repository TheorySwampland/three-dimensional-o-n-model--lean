module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Settle
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Assemble a public mark on the actual finite sample. The small
additive remainder of the true-spin replacement is accounted for
inside the height integral. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Draw

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Budget.Plan (Reserve Grid)
open Budget.Plan.Pulse (allowance order)
open Budget.Plan.Scale (step sigma epsilon)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian Filter
open scoped ENNReal

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m α C K κ F : ℝ}
    {a : Reserve α J} {i : Fin n} {u : Fin n → ℝ}
    {g : Problem n M δ m B} {hδ : 0 < δ} (w : Draw g hδ i ν a C p q s)

theorem replacement_scale (hm : 1 ≤ m) (hk : 0 < κ) (hr : 2 ≤ m^κ) :
    (ratio g.R w.j)^(-(2*κ)) ≤ (m^κ)⁻¹ / 2 := by
  have h := zero_lt_one.trans_le hm
  have hn := h.trans_le w.selected_ratio
  rw [Real.rpow_neg hn.le, ← one_div,← one_div,← div_mul_eq_div_div]
  refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
  rw [mul_comm (2:ℝ),Real.rpow_mul hn.le,Real.rpow_two,sq]
  have he := Real.rpow_le_rpow h.le w.selected_ratio hk.le
  exact mul_le_mul he (hr.trans he) zero_le_two (by positivity)

theorem substitute (hm : 1 ≤ m) (hk : 0 < κ) (hr : 2 ≤ m^κ)
    (u : Fin n → ℝ) (t : ℝ)
    (hs : let v := Function.update u i t
      w.t.Replaced w.U g.μ (boxSum ν B) g.W g.P (truth g.J ∪ (g.retained i v w.W).read)
        (g.active v w.W) w.W (2*κ)) :
    (∫⁻ ω, gain g (boxSum ν B) i u t (w.t.A w.U ω) ∂(w.t.law w.U).toMeasure) ≤
      (w.trial u t + ENNReal.ofReal (1 / ratio g.R w.j ^ 4)) +
        ENNReal.ofReal ((m^κ)⁻¹ / 2) * ENNReal.ofReal
          (g.budget (boxSum ν B) i (Function.update u i t) w.W) := by
  have hn := zero_lt_one.trans w.selected.one
  dsimp only [Grid.Replaced] at hs
  rw [← g.split_read i (Function.update u i t) w.ring,← g.budget_eq] at hs
  refine hs.trans ?_
  rw [add_assoc,add_comm (ENNReal.ofReal (1 / ratio g.R w.j ^ 4)) _]
  refine add_le_add le_rfl (ENNReal.ofReal_add_le.trans (add_le_add ?_ le_rfl))
  rw [ENNReal.ofReal_mul (Real.rpow_nonneg hn.le _)]
  exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (w.replacement_scale hm hk hr)) _

def mark (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B)
    (hM : 0 < M) (hm : 1 ≤ m) (hu : u ∈ cube (Fin n)) (hn : 343 ≤ ratio g.R w.j)
    (h₁ : allowance C (order (sigma α (step J))) ≤ K) (h₂ : 24*M*C^2 ≤ K)
    (hk : 8*κ ≤ epsilon α) (h₃ : 343*K ≤ (ratio g.R w.j)^((1:ℝ)/2))
    (h₄ : 4 * K * Grid.magneticConstant α C J ≤ (ratio g.R w.j)^(epsilon α/4))
    (hκ : 0 < κ) (hr : 2 ≤ m^κ) (hc : 2 ≤ F)
    (hs : ∀ v ∈ cube (Fin n), w.t.Replaced w.U g.μ (boxSum ν B) g.W g.P
      (truth g.J ∪ (g.retained i v w.W).read) (g.active v w.W) w.W (2*κ)) :
    Mark g hδ ν i u p q 2 F κ (w.t.Ω w.U) where
  ρ := w.t.law w.U
  A := w.t.A w.U
  W := w.W
  center := w.center
  subset := w.t.chosen (g.coreGap hδ i) w.width
  avoids := w.avoids
  magnetic := fun t => w.trial u t + ENNReal.ofReal (1 / ratio g.R w.j ^ 4)
  substitute := fun t ht => w.substitute hm hκ hr u t (hs _ (update_mem hu i ht))
  integrate := by
    rw [lintegral_add_right _ measurable_const,setLIntegral_const,
      Real.volume_Icc,sub_zero,ENNReal.ofReal_one,mul_one]
    exact Grid.shell_extra hm w.selected_ratio hc
      (w.average_trial hν hb hM hm hu hn h₁ h₂ hk h₃ h₄)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Draw
end
