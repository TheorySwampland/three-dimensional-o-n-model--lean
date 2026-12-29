module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Pair

/-! One actual advance preserves the pairing on every finite word.
The sum over all offsets transports the hidden reading while the cell
rule transports the marked letter. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open Push
open Orbit (Estimates)
open Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer (advance advance_apply)
open Finset

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {W : Reader A} {q : Letters A}
    {H : Field 2 → ℝ} {V : Field 2 → A → ℝ}
    {m : ℕ} {Δ a : ℝ} {K : Channel (width m) A} {hk : K.push q = q}

theorem Report.push (F : LocalTest.regular hk) (h : Report μ W F.val H V)
    (hw : Realizes μ Δ K q W a) (hμ : ConformalLaw μ Δ) (hh : Homogeneous q)
    (e : Estimates hk) (hc : Meet.Mixing.Interior K)
    (hH : Measurable H) (hV : ∀ b, Measurable (fun ω => V ω b))
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B)
    (hs : ∀ ω, ∑ b, V ω b = 0) :
    Report μ W (advance hh e F).val (blockField Δ m H) (G Δ K W V) := by
  intro S hz x
  let P := fun (d : Site) (y : ↥(K.support S) → A) (ω : Field 2) =>
    moved W H V (K.support S) y d (Sensor.D Δ m ω) * (K.block S y).mass x
  have hi (d) (y) : Integrable (P d y) μ.toMeasure :=
    (child_weight hμ W hH hV hb (K.support S) y d m).mul_const _
  rw [advance_apply,inner_sum]
  have hp (d : Site) :=
    pairing h hμ hh hk hH hV hb hs S x d
  simp_rw [hp]
  change (∑ d ∈ box m, ∫ ω, ∑ y, P d y ω ∂μ.toMeasure) = _
  rw [← integral_finsetSum _ fun d _ => integrable_finsetSum _ fun y _ => hi d y]
  apply integral_congr_ae
  filter_upwards [hw.translated hμ] with ω hω
  rw [sum_comm]
  have he := combine hc hz W H V Δ x ω
  rw [show probability W S x ω = probability (Sensor.step Δ K W) S x ω by
    unfold probability
    simp_rw [hω],show inserted W (G Δ K W V) S hz x ω =
      inserted (Sensor.step Δ K W) (G Δ K W V) S hz x ω by
        unfold inserted
        simp_rw [hω],← he]
  exact sum_congr rfl fun y _ => (sum_mul ..).symm

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field
end
