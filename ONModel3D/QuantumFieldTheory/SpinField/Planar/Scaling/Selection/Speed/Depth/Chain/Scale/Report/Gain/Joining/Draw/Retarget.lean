module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Record.Predicted

/-! Correct a complete private record by the change of its output
probability alone. Conditional on that output the entire fiber,
including all earlier grades, is preserved. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.History

open Filter Finset Carrier.Balance
open Carrier.Tier (Route kernel_floor)
open UniqueCFT.Report (Law)
open scoped Classical Topology

variable {A F U : Type}
    [Fintype A] [Nonempty A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype F] [Nonempty F] [MeasurableSpace F] [MeasurableSingletonClass F]
    [Fintype U] [Nonempty U] [MeasurableSpace U] [MeasurableSingletonClass U]
    {K : F → Law U} {b : U → A} {r : Route A F} {G : Book F U}
    (t : Track A r K b G) (H : F → Law A)

include t in
private theorem change_output (w : F) (g : A → ℝ) :
    ∑ u, (K w).mass u * ((H w).mass (b u) / (r.kernel w).mass (b u)) * g (b u) =
      (H w).mean g := by
  have he := t.channel w fun a => ((H w).mass a / (r.kernel w).mass a) * g a
  simp only [Law.mean,Function.comp_apply,← mul_assoc] at he
  refine he.trans (sum_congr rfl fun a _ => ?_)
  rw [mul_div_cancel₀ _ ((r.kernel w).positive a).ne']

def retarget (w : F) : Law U where
  mass u := (K w).mass u * ((H w).mass (b u) / (r.kernel w).mass (b u))
  positive u := mul_pos ((K w).positive u)
    (div_pos ((H w).positive _) ((r.kernel w).positive _))
  total := by simpa only [mul_one,Law.mean_const] using change_output t H w (fun _ => 1)

theorem retarget_mean (w : F) (g : A → ℝ) :
    (retarget t H w).mean (g ∘ b) = (H w).mean g :=
  change_output t H w g

theorem retarget_self : retarget t r.kernel = K := by
  funext w
  ext u
  change (K w).mass u * ((r.kernel w).mass (b u) / (r.kernel w).mass (b u)) = _
  rw [div_self ((r.kernel w).positive _).ne',mul_one]

theorem retarget_lower {δ κ : ℝ} (hκ : 0 < κ) (hK : ∀ w u, δ ≤ (K w).mass u)
    (hH : ∀ w a, κ ≤ (H w).mass a) (w : F) (u : U) :
    δ*κ ≤ (retarget t H w).mass u := by
  refine mul_le_mul (hK w u) ((hH w (b u)).trans ?_) hκ.le ((K w).positive u).le
  exact le_div_self ((H w).positive _).le ((r.kernel w).positive _) ((r.kernel w).le_one _)

theorem retarget_limit {ι : Type*} {l : Filter ι} {J : ι → F → Law A}
    (hj : ∀ w a, Tendsto (fun i => (J i w).mass a) l (𝓝 ((r.kernel w).mass a)))
    (w : F) (u : U) :
    Tendsto (fun i => (retarget t (J i) w).mass u) l (𝓝 ((K w).mass u)) := by
  have h := ((hj w (b u)).div_const ((r.kernel w).mass (b u))).const_mul ((K w).mass u)
  rw [div_self ((r.kernel w).positive _).ne',mul_one] at h
  exact h

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.History
end
