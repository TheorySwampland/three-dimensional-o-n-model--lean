module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Private
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Carrier.True.Tier.Operator
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Mixing.Block

/-! Pass translations and the cube and color action through a private
reading. The support estimate uses the original cell of the channel. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

open MeasureTheory Reference Carrier Reflect.Readout
open Meet.Restart
open Recovery.Letter.Restart.Symmetry (Group3 site)
open Stress.Fixed.Construction.Mesh.Root.Block (width)
open scoped Classical

variable {Ω A : Type} [MeasurableSpace Ω] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Nonempty A]
    {V : Finset Site} {f : (Site → A) → ℝ} {b m : ℕ}

omit [Nonempty A] in
theorem sample_relabel (U : Sensor Ω A) {ω τ : Ω} (u : Equiv.Perm Site) (v : Equiv.Perm A)
    (h : ∀ i a, (U.read τ i).mass (v.symm a) = (U.read ω (u i)).mass a) :
    (sample U ω).map (Layer.relabel u v) = sample U τ := by
  apply entries_injective
  funext S x
  rw [Tagged.Omit.relabel_entry,sample_entries,sample_entries]
  let e := S.equivMap u.toEmbedding
  refine (Fintype.prod_equiv e _ _ fun i => ?_).symm
  change (U.read τ i.val).mass (x i) =
    (U.read ω (u i.val)).mass (v (x (e.symm (e i))))
  rw [e.symm_apply_apply,← h,v.symm_apply_apply]

theorem value_relabel (U : Sensor Ω A) {ω τ : Ω} (u : Equiv.Perm Site) (v : Equiv.Perm A)
    (h : ∀ i a, (U.read τ i).mass (v.symm a) = (U.read ω (u i)).mass a) (hf : Reads V f) :
    value U f τ = value U (f ∘ Layer.relabel u v) ω := by
  rw [value,← sample_relabel U u v h,expect,ProbabilityMeasure.toMeasure_map,
    integral_map (Tagged.Omit.measurable_relabel u v).aemeasurable
      (Spin.word_measurable hf.support).aestronglyMeasurable]
  rfl

theorem value_shift (U : Sensor Ω A) {ω τ : Ω} (z : Site)
    (h : ∀ i, U.read τ i = U.read ω (z+i)) (hf : Reads V f) :
    value U f τ = value U (f ∘ Reference.shift z) ω :=
  value_relabel U (Equiv.addLeft z) (Equiv.refl A) (fun i a => congrArg (·.mass a) (h i)) hf

theorem shift (K : Channel b A) (hf : Reads V f) (z : Site) :
    value K.sensor (f ∘ Reference.shift z) =
      value K.sensor f ∘ Reference.shift (b • z) := by
  funext w
  refine (value_shift K.sensor (τ := Reference.shift (b • z) w) z ?_ hf).symm
  intro i
  apply congrArg K.rule
  funext j
  simp only [Channel.input,Reference.shift,smul_add,add_assoc]

theorem carry {β : Group3 →* Equiv.Perm A} {K : Channel (width m) A}
    (hk : Tier.Respects β K) (hf : Reads V f) (hs : ∀ a w, f (Spin.carry β a w) = f w) :
    ∀ a w, value K.sensor f (Spin.carry β a w) = value K.sensor f w := by
  intro a w
  have e : Layer.relabel (site (a⁻¹).1) (β a⁻¹) = Spin.carry β a := by
    funext x i
    rw [Layer.relabel,map_inv]
    rfl
  rw [← e,value_relabel K.sensor (site (a⁻¹).1) (β a⁻¹) (hk a⁻¹ w) hf,e,
    show f ∘ Spin.carry β a = f from funext (hs a)]

theorem support (K : Channel b A) (hf : Reads V f) : Reads (K.support V) (value K.sensor f) := by
  refine ⟨?_,fun w => (value_unit K.sensor hf w).1,fun w => (value_unit K.sensor hf w).2⟩
  obtain ⟨F,hF⟩ := Spin.read_word hf.support
  intro x y e
  have he (i : ↥V) : K.sensor.read x i.val = K.sensor.read y i.val := by
    exact congrArg K.rule (funext fun j => e _ (K.address i j).property)
  rw [value_word K.sensor hF]
  exact congrArg (fun k => (UniqueCFT.Report.Law.array k).mean F) (funext he)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
