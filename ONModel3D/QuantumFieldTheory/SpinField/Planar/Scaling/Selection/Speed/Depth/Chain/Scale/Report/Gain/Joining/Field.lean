module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Action
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Reader
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Restart.Omit.Field
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Initial.Reflect.Readout.Rare

/-! The initial reader on a half cell. Given the field, every finite
test is measurable on the union of its own cells. The reader and the
block rule use the same site and alphabet action. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory Reference Carrier Reflect.Readout
open Meet.Restart Tagged.Omit
open Recovery.Smooth.Exterior
open Recovery.Letter.Restart.Symmetry (Group3 site)
open QFTInfra.Foundation

variable {A : Type} [Fintype A] {U : Reader A} {β : Group3 →* Equiv.Perm A}
    {V : Finset Site} {f : (Site → A) → ℝ} {μ : FieldLaw 2}

def Turns (β : Group3 →* Equiv.Perm A) (U : Reader A) : Prop :=
  ∀ a ω i y, (U.sensor.read (transform a ω) i).mass ((β a).symm y) =
    (U.sensor.read ω (site a.1 i)).mass y

variable [MeasurableSpace A] [MeasurableSingletonClass A]

theorem Turns.symmetric (h : Turns β U)
    (hm : ∀ a, MeasurePreserving (transform a) μ.toMeasure μ.toMeasure) :
    Tier.Symmetric β (U.sensor.draw μ) :=
  fun a => invariant_draw U.sensor (hm a) (h a)

variable [Nonempty A]

theorem Turns.value (h : Turns β U) (hf : Reads V f)
    (hs : ∀ a w, f (Spin.carry β a w) = f w) (a : Group3) (ω : Field 2) :
    Joining.value U.sensor f (transform a ω) = Joining.value U.sensor f ω := by
  have he : Layer.relabel (site a.1) (β a) = Spin.carry β a⁻¹ := by
    funext w i
    change (β a).symm (w (site a.1 i)) = β a⁻¹ (w (site (a.1⁻¹)⁻¹ i))
    rw [map_inv,inv_inv]
    rfl
  rw [value_relabel U.sensor (site a.1) (β a) (h a ω) hf,he,
    show f ∘ Spin.carry β a⁻¹ = f from funext (hs a⁻¹)]

theorem value_translate (U : Reader A) (hf : Reads V f) (z : Site) (ω : Field 2) :
    value U.sensor f (ω.comp (Reference.translate z)) = value U.sensor (f ∘ Reference.shift z) ω := by
  refine value_shift U.sensor z (fun i => ?_) hf
  simp only [Reader.sensor,translate_add]
  rfl

theorem value_memLp (U : Reader A) (hf : Reads V f) (μ : FieldLaw 2) :
    MemLp (value U.sensor f) 2 μ.toMeasure := by
  obtain ⟨F,hF⟩ := Spin.read_word hf.support
  rw [value_word U.sensor hF]
  exact Meet.Mixing.Private.memLp _ _ _ _

theorem value_local (hU : Tight U) (hf : Reads V f) {D : Set (Point 2)}
    (h : ∀ i ∈ V, Metric.closedBall (Ball.origin i) (1/2) ⊆ D) :
    Measurable[information D] (value U.sensor f) := by
  obtain ⟨F,hF⟩ := Spin.read_word hf.support
  rw [value_word U.sensor hF]
  refine Finset.measurable_sum _ fun y _ => Measurable.mul ?_ measurable_const
  change Measurable[information D] (fun ω => ∏ i : ↥V, (U.sensor.read ω i.val).mass (y i))
  exact Finset.measurable_prod _ fun i _ =>
    (hU.read i.val (y i)).mono (information_mono (h i i.property)) le_rfl

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
