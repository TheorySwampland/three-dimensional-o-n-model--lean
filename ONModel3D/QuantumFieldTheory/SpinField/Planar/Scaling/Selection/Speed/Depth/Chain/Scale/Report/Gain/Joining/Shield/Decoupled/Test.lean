module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Table
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Decoupled.Value
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Turn.Product.Test

/-! Holding all other frozen activities fixed, a real derivative coefficient acts by a bounded measurable table in the remaining position. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record

open Network Network.Flow MeasureTheory
open Scaling.Selection.Letter.Period.Magnetic (N)
open Scaling.Selection.Letter.Period.Magnetic.Initial (Tested swap)
open Function (update)
open Acceleration.Support (tensor)

variable {W U : Type} [MeasurableSpace W] [MeasurableSpace U] {p : ℕ}
    {R : Fin p → Type} [∀ i, MeasurableSpace (R i)]
    (a : ∀ i, R i) (ψ : U × (∀ i, R i) → W) (b : U × (∀ i, R i) → ℝ)
    (hψ : Measurable ψ) (hb : Measurable b) (h₁ : ∀ z, |b z| ≤ 1)

theorem tested_attach (x : N U) (v : ∀ i, N (R i)) (i : Fin p) (f : Table.Map W) :
    Tested (fun M => N.eval _ (attach a ψ b hψ hb h₁ x (update v i M)) f) := by
  let T := N.pull ψ b hψ hb zero_le_one h₁ f
  obtain ⟨L,hL⟩ := Turn.tested_tensor a v i (N.average x (N.pre Prod.swap measurable_swap T))
  refine ⟨L,fun M => ?_⟩
  change N.eval _ (N.push ψ b hψ hb zero_le_one h₁ (N.product x (tensor a (update v i M)))) f = _
  rw [N.eval_push,Scaling.Selection.Letter.Period.Magnetic.Initial.swap]
  exact hL M

theorem tested_values (x : ℕ → N U) (v : ∀ i, N (R i)) (i : Fin p)
    (T : Reading W) (θ : Wide) (t : ℝ) (m : ℕ) (z : ℕ × ℕ) :
    Tested (fun M => values T θ (fun j => attach a ψ b hψ hb h₁ (x j)) t m (update v i M) z) :=
  ((tested_attach a ψ b hψ hb h₁ (x (m+z.1)) v i (T θ z.2)).mul (t^z.1)).mul (t^z.2)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Shield.Frontier.Letter.Activation.Record
end
