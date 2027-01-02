module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Estimate.Sequence
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Fold.Lag.Puncture.Trace.Estimate.Depth
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! The decay exponent is fixed before choosing the transfer tolerance, the large domain or the target precision. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate

open Filter Real
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Equator.Window.Ramp.Budget.Plan.Scale (State Growth leg leg_pos)
open Selection.Observation.Estimate
open TreeJet.Elevation (height)
open Expense (Position)
open Wedge (unit)
open scoped Classical Topology

variable {ν : State} {L r d l j m k n : ℕ} {p : Site}
    {M N W α C η σ ε b θ τ t : ℝ}

theorem decrease (a : Growth ν α C) (k : ℕ) :
    ∀ n ≤ k+1, ∀ b : ℝ, 0 < b →
    ∃ σ ∈ Set.Ioc (0:ℝ) 1, ∀ M N W : ℝ, 0 ≤ M → 0 ≤ N → 0 ≤ W →
      ∀ᶠ t : ℝ in atTop, Falls ν n α M N W b σ t k := by
  intro n
  induction n with
  | zero =>
    intro _ b _
    refine ⟨1,⟨one_pos,le_rfl⟩,?_⟩
    intro M N W _ _ _
    filter_upwards with t l R L j m p B E A hE _ _ hA d hl hR _
    rw [hA.zero]
    positivity
  | succ n ih =>
    intro hk b hb
    obtain ⟨τ,hτ,hprev⟩ := ih (by omega) (b/2) (half_pos hb)
    let θ := min (b/4) (τ/8)
    have hθ : 0 < θ := lt_min (by positivity) (div_pos hτ.1 (by norm_num))
    have h₀ : 4*θ ≤ b := by linarith only [show θ ≤ b/4 from min_le_left ..]
    have h₁ : 8*θ ≤ τ := by linarith only [show θ ≤ τ/8 from min_le_right ..]
    let σ := min (α*θ/4) (τ/4)
    have hα := a.pos
    have hs : 0 < σ := lt_min (by positivity) (div_pos hτ.1 (by norm_num))
    have hs₁ : 2*σ ≤ α*θ/2 := by linarith only [show σ ≤ α*θ/4 from min_le_left ..]
    have hs₂ : 2*σ ≤ τ/2 := by linarith only [show σ ≤ τ/4 from min_le_right ..]
    refine ⟨σ,⟨hs,by linarith only [hs₂,hτ.2]⟩,?_⟩
    intro M N W hM hN hW
    let Z := Wedge.price M N W C k
    have hZ : 0 ≤ Z := by
      have := a.constant_pos
      dsimp only [Z,Wedge.price]
      positivity
    filter_upwards [hprev M N W hM hN hW,depth hb hθ h₀,eventually_gt_atTop 0,
      (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hs)).eventually_ge_atTop (Z+10*C^2)]
      with t hprev hd ht he l R L j m p B E A hE hl hp hA d h₁₆ hR hD
    obtain ⟨r,hr,h₂,hrd,h₃,h₄⟩ := hd l d hl hD
    have hr' : r ≤ R := by omega
    have hh := hprev hE hl hp hA r hr hr' h₂
    have h₅ := leading a (hp d (by omega) hR) hM hN hW (show n ≤ k by omega) hθ ht h₃ L
    have h₆ := prior a h₁ (by omega : 0 < r) hrd h₄ ht.le L
    exact sum_step hE h₅ h₆ (combine hZ (by positivity) ht.le hs₁ hs₂ he _)
      ((hA.step n (by omega) d h₁₆ hR r hr hrd hr').trans
        (add_le_add (add_le_add le_rfl
          (mul_le_mul_of_nonneg_left hh (by positivity))) le_rfl))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Fold.Lag.Puncture.Trace.Estimate
end
