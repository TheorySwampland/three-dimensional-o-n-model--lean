module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Return.Flow.Balance

/-! A noisy reading of already pinned spins cannot change any
forecast. The bound compares the enlarged report at the original
pins with the original report after disclosing the new sites. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow

open MeasureTheory StatisticalMechanics StatisticalMechanics.FixedCenter.Five
open StatisticalMechanics.LayerBridge.Capacity (splice)
open StatisticalMechanics.PhaseDiagram.Decay.Deficit.Table.Moment (Bounded)
open NonGaussian.Bridge.Prediction (coord coord_cont)
open Stress.Fixed.Construction.Posterior.Precision
open Scaling.Equator.Window.Bridge (Channel)
open Scaling.Equator.Window.Bridge.Channel (Data extend)

variable {I E K L : Type} [Fintype I] [Fintype E] [DecidableEq I] [Fintype K] [Fintype L]
    (A : Channel I K) (B : Channel I L) (g : NonGaussian.Bridge.Graph I E) (S : Finset I)

local notation "SpinSpace" => (I → Spin 2)

open Scaling.Equator.Window.Bridge

theorem fixed (hb : ∀ i, B.atSite i ∈ S) (F : SpinSpace → ℝ) (p : Data I (K ⊕ L)) :
    (A.join B).value g S F p = A.value g S F (before p) := by
  let y := p.2 ∘ Sum.inl
  let z := p.2 ∘ Sum.inr
  have he : p.2 = Sum.elim y z := funext fun k => by cases k <;> rfl
  have hi : B.input S p.1 = fun _ => B.signal p.1 := by
    funext η i
    simp [Channel.input,Channel.signal,coord,splice,hb i]
  change (A.join B).forecast g S p.1 p.2 F = A.forecast g S p.1 y F
  rw [Channel.forecast,Channel.posterior,A.join_input,he,←
    Joined.successive _ (A.input_cont S p.1).measurable (B.input_cont S p.1).measurable]
  let P := A.posterior g S p.1 y
  change (∫ η, F (splice S η p.1) ∂Heat.post P (B.input S p.1) 1 z) =
    ∫ η, F (splice S η p.1) ∂P
  have hp := Heat.pdf_pos one_pos (B.signal p.1) z
  rw [Heat.integral_post P (B.input_cont S p.1).measurable one_pos,hi]
  simp only [Heat.density,integral_const,probReal_univ,one_smul,integral_mul_const,
    mul_div_cancel_right₀ _ hp.ne']

variable {F : (I → Spin 2) → ℝ} {D : Finset I}

theorem estimate_exact (hb : ∀ i, B.atSite i ∈ S) (hf : Continuous F)
    (hF : ∀ σ, |F σ| ≤ 1) :
    (A.join B).estimate g S F 2 = A.estimate g S F 2 := by
  unfold Channel.estimate
  simp_rw [fixed A B g S hb]
  exact earlier A B g S ((A.value_bounded g S hf hF).pow 2)

theorem pin (hD : S ⊆ D) (hb : ∀ i, B.atSite i ∈ D)
    (hf : Continuous F) (hF : ∀ σ, |F σ| ≤ 1) :
    (A.join B).estimate g S F 2 ≤ A.estimate g D F 2 :=
  ((A.join B).estimate_mono g S hD even_two hf hF).trans_eq (estimate_exact A B g D hb hf hF)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Return.Flow
end
