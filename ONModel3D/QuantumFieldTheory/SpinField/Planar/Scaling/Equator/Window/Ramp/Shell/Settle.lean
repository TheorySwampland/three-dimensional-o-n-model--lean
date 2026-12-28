module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell.Payment
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Budget.Plan.Scale.Panel
import Mathlib.Tactic.Positivity

/-! Complete the actual magnetic experiment on the common grid.
Its height average consumes half the incoming allowance, with a
separate inverse-square error for the clipped magnetic channels. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell

open MeasureTheory Finset StatisticalMechanics UniqueCFT.Entropy
open Budget.Trial
open Budget.Plan (Reserve Grid)
open Budget.Plan.Pulse (allowance order)
open Budget.Plan.Scale (step sigma epsilon)
open Stress.Fixed.Construction.Mesh.Height.Minimum (cube)
open NonGaussian Filter
open scoped ENNReal

variable {ν : Channel.State} {n B J p q s : ℕ} {M δ m α C K κ : ℝ}
    {a : Reserve α J} {i : Fin n} {u : Fin n → ℝ}
    {g : Problem n M δ m B} {hδ : 0 < δ}

namespace Draw

variable (w : Draw g hδ i ν a C p q s)

def trial (u : Fin n → ℝ) (t : ℝ) :=
  w.t.magnetic w.U g.μ (boxSum ν B) g.W g.P (g.seen (i.val+1) (Function.update u i t))

theorem average_trial (hν : IsFreeBoundaryState betaChi ν) (hb : 0 < B)
    (hM : 0 < M) (hm : 1 ≤ m) (hu : u ∈ cube (Fin n)) (hn : 343 ≤ ratio g.R w.j)
    (h₁ : allowance C (order (sigma α (step J))) ≤ K) (h₂ : 24*M*C^2 ≤ K)
    (hk : 8*κ ≤ epsilon α) (h₃ : 343*K ≤ (ratio g.R w.j)^((1:ℝ)/2))
    (h₄ : 4 * K * Grid.magneticConstant α C J ≤ (ratio g.R w.j)^(epsilon α/4)) :
    (∫⁻ t in Set.Icc (0:ℝ) 1, w.trial u t) ≤
      ENNReal.ofReal ((m^κ)⁻¹/2) * g.amount (boxSum ν B) i.val u + ENNReal.ofReal (1/m^2) := by
  have hK := le_trans (by positivity : 0 ≤ 24*M*C^2) h₂
  have hi := g.info_nonneg (boxSum ν B) hb hδ i u
  have hU : w.U ⊆ move g.y (box (2*g.R)) := Budget.Geometry.core_cover ..
  have he : allowance w.t.C (order w.t.σ) / ratio g.R w.j ^ 4 ≤ K / ratio g.R w.j ^ 4 := by
    rw [Grid.σ,w.alignment.growth,w.alignment.constant,w.alignment.steps]
    exact div_le_div_of_nonneg_right h₁ (by positivity)
  have hκ : 8*κ ≤ epsilon w.t.α := by rwa [w.alignment.growth]
  have hr : 4 * K * Grid.magneticConstant w.t.α w.t.C w.t.J ≤
      (ratio g.R w.j)^(epsilon w.t.α/4) := by
    rwa [w.alignment.growth,w.alignment.constant,w.alignment.steps]
  exact (w.plan hν hb hM hu).shell_panel
    (D := fun t => g.seen (i.val+1) (Function.update u i t)) hU hn hm w.selected_ratio hi hK he
    (mul_le_mul_of_nonneg_right h₂ hi) le_rfl hκ h₃ hr (g.resamples hb) g.P_local
    (fun _ _ => g.seen_local _ _) w.room
    (fun _ h => Budget.Plan.Measurable.integrable_cmi g (boxSum ν B) hb hδ i hu (w.inside h))

end Draw

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Window.Ramp.Shell
end
