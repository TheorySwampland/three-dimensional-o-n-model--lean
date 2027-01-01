module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Shrink
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring.Tree

/-! The extra private letters fill just the missing center of
the physical box. The outer part recovers the original key
without any choice of padding value. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring

open MeasureTheory ProbabilityTheory Filter
open Recovery.Letter (Word)
open Recovery.Layer.Band.Tree (outer extra glue extra_glue)
open scoped Classical ProbabilityTheory

variable {Ω U V A C : Type} [MeasurableSpace Ω]
    [mU : MeasurableSpace U] [mV : MeasurableSpace V]
    [StandardBorelSpace U] [StandardBorelSpace V] [Nonempty U] [Nonempty V]
    [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {δ : ℝ}
    {x : Ω → U} {z : Ω → V} {R : Ω → C} {F : Ω → ℝ}
    {m n : ℕ} (e : C ≃ (↥(outer m n) → A))
    {p : Measure (Word A m)} [IsProbabilityMeasure p]

def complete (R : Ω → C) (q : Ω × Word A m) : Word A n :=
  glue m n q.2 (e (R q.1))

abbrev keys (R : Ω → C) := MeasurableSpace.comap R ⊤

omit [MeasurableSpace Ω] in
theorem complete_lower (R : Ω → C) :
    (keys R).comap (Prod.fst : Ω × Word A m → Ω) ≤
      (inferInstance : MeasurableSpace (Word A n)).comap (complete e R) := by
  let : MeasurableSpace C := ⊤
  have h : Measurable[(inferInstance : MeasurableSpace (Word A n)).comap (complete e R),
      (⊤ : MeasurableSpace C)] (R ∘ (Prod.fst : Ω × Word A m → Ω)) := by
    have he : R ∘ (Prod.fst : Ω × Word A m → Ω) =
        (e.symm ∘ extra m) ∘ complete e R := by
      funext q
      simp only [Function.comp_apply,complete,extra_glue,Equiv.symm_apply_apply]
    rw [he]
    exact (measurable_of_finite _).comp (comap_measurable _)
  rw [keys,MeasurableSpace.comap_comp]
  exact h.comap_le

omit [MeasurableSpace Ω] in
theorem complete_upper (R : Ω → C) :
    (inferInstance : MeasurableSpace (Word A n)).comap (complete e R) ≤
      (keys R).prod (inferInstance : MeasurableSpace (Word A m)) := by
  have h : Measurable[(keys R).prod (inferInstance : MeasurableSpace (Word A m)),
      (⊤ : MeasurableSpace C)] (R ∘ (Prod.fst : Ω × Word A m → Ω)) :=
    (comap_measurable _).comp measurable_fst
  let : MeasurableSpace C := ⊤
  have : Finite C := Finite.of_injective e e.injective
  have : MeasurableSingletonClass C := ⟨fun _ => trivial⟩
  exact ((measurable_of_finite (fun a : Word A m × C => glue m n a.1 (e a.2))).comp
    (measurable_snd.prodMk h)).comap_le

theorem complete_measurable (h : keys R ≤ (inferInstance : MeasurableSpace Ω)) :
    Measurable (complete e R) :=
  Measurable.of_comap_le ((complete_upper e R).trans (MeasurableSpace.prod_mono h le_rfl))

theorem padded (hx : Measurable x) (hz : Measurable z)
    (hr : keys R ≤ (inferInstance : MeasurableSpace Ω))
    (hf : Measurable[mU.comap x] F)
    (he : Stress.Fixed.Gap.Report.error (μ.prod p) (x ∘ Prod.fst) (z ∘ Prod.fst)
      (complete e R) ≤ δ) :
    Padded μ (keys R) (mV.comap z) F δ := by
  refine ⟨Word A m,inferInstance,p,inferInstance,_,_,?_,complete_lower e R,complete_upper e R,
    le_refl ((mV.comap z).comap Prod.fst)⟩
  rw [MeasurableSpace.comap_comp]
  refine ⟨U,V,Word A n,mU,mV,inferInstance,inferInstance,inferInstance,inferInstance,
    inferInstance,x ∘ Prod.fst,z ∘ Prod.fst,complete e R,
    hx.comp measurable_fst,hz.comp measurable_fst,complete_measurable e hr,rfl,rfl,
    ?_,he⟩
  rw [← MeasurableSpace.comap_comp]
  exact hf.comp (comap_measurable _)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Radial.Magnetic.Word.Ring
end
