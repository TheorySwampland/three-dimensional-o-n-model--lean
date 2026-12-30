module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Tree.Word
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Push.Network
import all ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Low.Tree

/-! A conditional mean of a hidden observable sees the posterior
of a deep tree as one field dilation. No separation of the observed
letters from the hidden support is necessary. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal

open Critical MeasureTheory Reference Stress Finset
open Selection.Letter.Packet Selection.Letter.Packet.Field
open Selection.Meet Selection.Meet.Reading
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open Recovery.Layer.Band.Tree (extent width_extent)
open Equator.Rigid (normalizedLaw normalizedKernel)
open scoped Classical RealInnerProductSpace

variable {A : Type} [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Nonempty A] {μ Q : FieldLaw 2} {m : ℕ} {Δ a : ℝ} {q : Letters A}
    {J : Channel (width m) A} {W : Reader A} {H : Field 2 → ℝ} {F : Hilbert q}

omit [Nonempty A] in
def Reports (μ : FieldLaw 2) (W : Reader A) (F : Hilbert q) (H : Field 2 → ℝ) : Prop :=
  ∀ (S : Finset Site) (x : ↥S → A), ⟪(Hilbert.tests q).word S x,F⟫ =
    ∫ ω, H ω * probability W S x ω ∂μ.toMeasure

theorem Reports.predict (hr : Reports μ W F H) (hh : Integrable H μ.toMeasure)
    (hj : J.push q = q) (hc : Mixing.Interior J) (hμ : ConformalLaw μ Δ)
    (hw : Realizes μ Δ J q W a) :
    Reports μ W (Orbit.step hj F) (H ∘ Sensor.D Δ m) := by
  intro S x
  have hi (y : ↥(J.support S) → A) :
      Integrable (fun ω => H ω * probability W (J.support S) y ω) μ.toMeasure := by
    simp_rw [mul_comm (H _) (probability _ _ _ _)]
    exact Image.weighted_integrable (Image.weight_measurable W _ y) (Image.weight_bounds W _ y) hh
  have hd := Sensor.preserving hμ m
  have he (y : ↥(J.support S) → A) :
      (∫ z in event (J.support S) y, F z ∂q.toMeasure) =
      ∫ ω, H (Sensor.D Δ m ω) * probability W (J.support S) y (Sensor.D Δ m ω) ∂μ.toMeasure := by
    refine (L2.inner_indicatorConstLp_one (measurable_event _ y)
      (measure_ne_top _ _) F).symm.trans ((hr _ y).trans ?_)
    conv_lhs => rw [← hd.map_eq]
    exact integral_map hd.measurable.aemeasurable (by
      rw [hd.map_eq]
      exact (hi y).aestronglyMeasurable)
  refine (L2.inner_indicatorConstLp_one (measurable_event S x)
    (measure_ne_top _ _) (Orbit.step hj F)).trans ?_
  rw [Terminal.column hj S x _ (show J.support S ⊆ J.support S from le_rfl)]
  simp_rw [he,← integral_mul_const]
  have hi' (y : ↥(J.support S) → A) :
      Integrable (fun ω => H (Sensor.D Δ m ω) * probability W (J.support S) y (Sensor.D Δ m ω) *
        (J.block S (project (show J.support S ⊆ J.support S from le_rfl) y)).mass x)
        μ.toMeasure := (hd.integrable_comp_of_integrable (hi y)).mul_const _
  rw [← integral_finsetSum _ fun y _ => hi' y]
  refine integral_congr_ae ?_
  filter_upwards [hw.translated hμ] with ω hω
  simp only [mul_assoc,← mul_sum,Function.comp_apply]
  refine congrArg (H (Sensor.D Δ m ω) * ·) ?_
  refine (Fintype.sum_equiv (Push.unpack hc S) _
    (Push.readout (Push.cells J W Δ S ω) J.rule x) (Push.grouped hc W Δ S ω x)).trans ?_
  rw [Push.independent]
  refine prod_congr rfl fun i _ => ?_
  change _ = (W.sensor.read ω i.val).mass (x i)
  rw [Push.conditionals,← hω i.val]

theorem Reports.tree {v : Model Q Δ m A} {Y : Hilbert v.q}
    (hr : Reports (normalizedLaw Q) v.W Y H) (hh : Integrable H (normalizedLaw Q).toMeasure)
    (S : Finset Site) (g : (↥S → A) → ℝ) (k : ℕ) :
    ⟪(Hilbert.tests v.q).expand S g,(Orbit.step v.fixed ^ (k+1)) Y⟫ =
      ∫ ω, H (Sensor.D Δ (extent m k) ω) *
        Low.value v.W S g ω ∂(normalizedLaw Q).toMeasure := by
  obtain ⟨J,hi,_,hm,he⟩ := compressed v.interior v.actual.margin k
  have hj := stationary_tree v.fixed v.interior hi he
  have hμ := v.system.normalized
  have hw := realization v.interior hμ v.actual hi hm he
  rw [posterior_tree v.fixed v.interior hi he hj]
  exact Low.linear v.W S g ((Sensor.preserving hμ (extent m k)).integrable_comp_of_integrable hh)
    _ (hr.predict hh hj hi hμ hw S)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.Spin.Signal
end
