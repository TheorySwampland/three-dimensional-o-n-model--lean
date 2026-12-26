module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin.Separate

/-! For a dual test of order q, cancellation of degree below 2qt gains t powers in the layer. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin

open Finset MeasureTheory Cumulant
open QFTInfra.LatticeMaximalCorrelation (Normal IsReflectionPositiveState)

variable {N : ℕ+} {i j : Fin N} {ν : ProbabilityMeasure (SpinConfiguration N)}
  {p a : ℤ} {x z o : Site} {q t k l d n w R s : ℕ} {β ρ b B m : ℝ}
  {Z F : SpinConfiguration N → ℝ} {H : Site → Site → ℝ} {γ : Site → ℝ}

open CenterPlane Stiffness.Markov
open Table.Smooth (box)

/-- The estimate concerns every signed stencil, including dilations of the original row. -/
def Estimate (f : Site → ℝ) (w l t : ℕ) (B : ℝ) : Prop :=
  ∀ (s : ℕ), 1 ≤ s → 8*s ≤ w → ∀ m γ, Source.Cancels s l m γ →
    |action s γ f| ≤ m * B * ((s:ℝ)/w)^t

def factor (q t : ℕ) : ℝ := 2 + Source.gain^(t*(2*q))

theorem factor_pos (q t : ℕ) : 0 < factor q t := by
  have : 0 < Source.gain := by norm_num [Source.gain]
  unfold factor
  positivity

theorem high (hr : IsReflectionPositiveState ν.toMeasure)
    (hz : Dual ν.toMeasure q Z) (hZ : Measurable[past N p] Z)
    (hf : Tame F) (hF : Measurable[observed N (level 0 a)] F)
    (hb : 0 < B) (hm : ∫ σ, |F σ|^(2*q) ∂ν.toMeasure ≤ B^(2*q))
    (hw : 1 ≤ w) (hp : 2*p + w ≤ 2*a) (ht : 1 ≤ t) :
    Estimate (pair ν Z F) w (t*(2*q)) t (factor q t * B) := by
  intro s hs _ m γ hc
  let δ := ((s:ℝ)/w)^t
  have hd : 0 < δ := by unfold δ; positivity
  let X := clip (cap δ q) Z
  let Y := clip (B/δ) F
  have h₁ : Measurable[past N p] X := measurable_const.max (hZ.min measurable_const)
  have h₂ : Measurable[observed N (level 0 a)] Y := measurable_const.max (hF.min measurable_const)
  have hq := hz.order
  have h₃ := separated hr h₁ h₂ (abs_clip_le_cut (by unfold cap; positivity : 0 ≤ cap δ q) Z)
    (abs_clip_le_cut (by positivity : 0 ≤ B/δ) F) hw hp
      (Nat.mul_pos ht (Nat.mul_pos (by decide) (by omega))) hc
  rw [gain_eq hs hw hq B m] at h₃
  have h₄ : |action s γ (pair ν Z F) - action s γ (pair ν X Y)| ≤ m * (2*δ*B) := by
    rw [action_sub]
    refine action_le hc (by positivity) fun z _ => ?_
    exact truncate hz (move_tame hr hf z) hd hb ((move_moment hr hf z (2*q)).trans_le hm)
  refine le_trans (sub_le_iff_le_add.mp (abs_sub_abs_le_abs_sub _ _ |>.trans h₄)) ?_
  refine (add_le_add le_rfl h₃).trans_eq ?_
  dsimp only [factor,δ]
  ring

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Deficit.Fine.Thin
end
