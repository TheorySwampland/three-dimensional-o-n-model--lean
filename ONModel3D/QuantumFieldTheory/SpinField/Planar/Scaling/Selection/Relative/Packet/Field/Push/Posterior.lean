module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Move
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Layer.Block

/-! On each column use the actual reverse matrix, then transport the
shifted fine-cylinder pairing by the field law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push

open Reference MeasureTheory Meet.Reading
open scoped RealInnerProductSpace Classical

variable {A : Type} [Fintype A]

open Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Meet.Restart.Layer (translate)
open Finset

variable [MeasurableSpace A] [MeasurableSingletonClass A] [Nonempty A]
    {μ : FieldLaw 2} {W : Reader A} {q : Letters A}
    {H : Field 2 → ℝ} {V : Field 2 → A → ℝ} {F : Hilbert q}
    {m : ℕ} {Δ : ℝ} {K : Channel (width m) A}

theorem pairing (h : Report μ W F H V) (hμ : ConformalLaw μ Δ) (hh : Homogeneous q)
    (hk : K.push q = q)
    (hH : Measurable H) (hV : ∀ b, Measurable (fun ω => V ω b))
    (hb : ∃ B, ∀ ω, |H ω| ≤ B ∧ Variation V ω ≤ B) (hs : ∀ ω, ∑ b, V ω b = 0)
    (S : Finset Site) (x : ↥S → A) (u : Site) :
    ⟪(Hilbert.tests q).word S x,Orbit.step hk (translate hh u F)⟫ =
      ∫ ω, ∑ y : ↥(K.support S) → A,
        moved W H V (K.support S) y u (Sensor.D Δ m ω) * (K.block S y).mass x ∂μ.toMeasure := by
  refine (L2.inner_indicatorConstLp_one (measurable_event S x)
    (measure_ne_top _ _) (Orbit.step hk (translate hh u F))).trans ?_
  rw [Meet.Terminal.column hk S x _ (show K.support S ⊆ K.support S from le_rfl)]
  simp_rw [shift_pair h hμ hh hH hV hb hs _ _ _ m]
  rw [integral_finsetSum _ fun y _ =>
    (child_weight hμ W hH hV hb (K.support S) y u m).mul_const _]
  refine sum_congr rfl fun _ _ => ?_
  rw [integral_mul_const]
  rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Push
end
