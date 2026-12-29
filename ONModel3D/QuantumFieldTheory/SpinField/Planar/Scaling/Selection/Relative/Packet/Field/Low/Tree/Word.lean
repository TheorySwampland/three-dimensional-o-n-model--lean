module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Tree.Remote
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Posterior
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Tree.Reader

/-! An exterior word against one posterior of a collapsed channel
is the field pairing with a fine mean. Only the output reader is
replaced using the fixed equation. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low

open Critical MeasureTheory Reference Meet Meet.Reading Stress
open Stress.Fixed.Construction.Mesh.Root.Block (width width_pos)
open Recovery.Layer.Band.Tree (extent)
open Equator.Rigid (normalizedLaw)
open Overlap Finset StatisticalMechanics
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [Nonempty A] {r n : ℕ} {J : Channel (width r) A}

variable [MeasurableSpace A] [MeasurableSingletonClass A]
    {q : Letters A} {μ : FieldLaw 2} {W : Reader A} {Δ a : ℝ}

theorem remote_word (hj : J.push q = q) (hc : Mixing.Interior J) (hh : Homogeneous q)
    (hμ : ConformalLaw μ Δ) (hw : Realizes μ Δ J q W a) (hn : n ≤ r)
    {S : Finset Site} (hs : 0 ∉ S) (x : ↥S → A) (f : (↥(box n) → A) → ℝ) :
    ⟪(Hilbert.tests q).word S x, Orbit.step hj ((Hilbert.tests q).expand (box n) f)⟫ =
      ∫ ω, mean W n f (Sensor.D Δ r ω) * probability W S x ω ∂μ.toMeasure := by
  let T := J.support S ∪ region J n 0
  have ht : region J n 0 ⊆ T := subset_union_right
  have hu : J.support S ⊆ T := subset_union_left
  have hb : box n ⊆ T := by
    intro j hj
    exact ht (mem_union_left _ (show j ∈ move 0 (box n) by
      simpa only [zero_add] using (mem_move 0 j).mpr hj))
  have hh' := observed hj hh hμ hw S x 0 f ht hu
  rw [Restart.Layer.translate_zero,ContinuousLinearMap.id_apply] at hh'
  refine hh'.trans (integral_congr_ae ?_)
  filter_upwards [hw.translated hμ] with ω hω
  have hr (j : Site) (b : A) :
      (chances J (fine W Δ r ω) j).mass b = (W.sensor.read ω j).mass b := by
    rw [hω j,Sensor.step_read]
    rfl
  have he (y : ↥T → A) : Reading.project ht y ∘ slot J n 0 = Reading.project hb y := by
    funext j
    exact congrArg y (Subtype.ext (zero_add j.val))
  simp_rw [he]
  refine (remote_table hc hn hu hb (fine W Δ r ω) hs x f).trans ?_
  simp only [mean,probability,UniqueCFT.Report.Law.mean,hr]
  exact congrArg (· * probability W S x ω) (sum_congr rfl fun y _ => mul_comm ..)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Packet.Field.Low
end
