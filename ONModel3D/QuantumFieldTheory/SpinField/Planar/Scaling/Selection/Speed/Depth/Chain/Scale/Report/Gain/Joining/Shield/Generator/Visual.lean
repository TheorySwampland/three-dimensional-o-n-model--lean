module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Generator.Transfer
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Activation.Assigned

/-! The positional rule is applied on the same measurable set at
both widths. Its density identity implies naturality of the full
labelled insertion. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter

open Finset
open scoped Classical

namespace Activation

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Acceleration.Support (Fiber Space)
open Acceleration.Start (cost_nonneg)

variable {κ I Z : Type} [Fintype I] [Fintype Z] [DecidableEq I]
    {F : Frame κ} {η θ : Wide} {u r B C : ℝ} {X : Finset Site}

open Acceleration.Start.Local
open Acceleration.Start (damp)
open Network.Volume

namespace Gate

variable {b : ℝ} (G : Gate I F u r X)
    (P : ∀ (_ : Wide) (j : ℕ) (_ : Finset I) (_ : I) (_ : Z), Image F u r X b (C^(j+1)))

def Coherent (η θ : Wide) : Prop :=
  ∀ a d : Wide, η.val < a.val → a.val ≤ d.val → d.val ≤ θ.val →
    ∀ j S i z w, ∀ x ∈ region r X, G.pick S w x = some i →
      (P d j S i z).action w x = (P a j S i z).action w x ∧
      (P d j S i z).weight w x * damp F (d.val-a.val) ((P a j S i z).action w x).val =
        damp F (d.val-a.val) w.val * (P a j S i z).weight w x

theorem priced (hb : 0 < b) (hu : b ≤ 2) (hC : 0 ≤ C) (hr : 0 < r)
    (hp : G.Coherent P η θ) :
    (G.patch (η := η) (θ := θ) P hb hu hC hr).Priced := by
  intro a d ha hd ht j S i z w f g he
  simp only [patch,N.eval_reindex,eval,N.pre_apply,Image.result]
  rw [← integral_const_mul]
  refine setIntegral_congr_fun (region_measurable r X) ?_
  intro x hx
  by_cases hh : G.pick S w x = some i
  · obtain ⟨ho,hv⟩ := hp a d ha hd ht j S i z w x hx hh
    simp only [ite_eq_left hh,ho,← he,← mul_assoc,hv]
  simp only [ite_eq_right hh,mul_zero]

end Gate

end Activation

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter
end
