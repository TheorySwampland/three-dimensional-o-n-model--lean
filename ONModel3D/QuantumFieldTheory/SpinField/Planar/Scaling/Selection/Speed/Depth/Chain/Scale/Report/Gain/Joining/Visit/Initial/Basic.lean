module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Closure
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Period.Magnetic.Initial.Tagged

/-! Specify the compact exponential integrability used by the local Fourier construction, retaining the original representation at the base law. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving

open MeasureTheory Network Network.Flow Finset Metric Critical
open Flow.Slot (Local Mass point)
open Reference (Reader)
open Stress.Shear.Net.Law (memLp_product)
open Packing (Points cube)
open scoped Classical

variable {κ A : Type} [Fintype A] {F : Network.Flow.Frame κ} {u q d Δ σ : ℝ}
    {μ : FieldLaw 2} {Z : Field 2 → ℝ} {L : Table.Map (Local F u)}
    {g : Layout F u q} {η : Wide} {Y : A → Mass F u} {T : Reader A}

structure Bounded (q : ℝ) (μ : FieldLaw 2) : Prop where
  products : Collision.HasProducts μ
  exponential : ∀ f : SpinTest 2, Supported q f →
    MemLp (fun ω => Real.exp |ω f|) 2 μ.toMeasure

structure External (g : Layout F u q) (η : Wide) (d : ℝ) (μ : FieldLaw 2)
    (L : Table.Map (Local F u)) (Z : Field 2 → ℝ) : Prop where
  bounded : Bounded q μ
  moment : MemLp Z 2 μ.toMeasure
  pair : ∀ (k : ℕ) (c : Fin k → Fin 2) (f : Fin 2 → RealTest),
    (∀ j, tsupport ⇑(f j) ⊆ closedBall 0 q) →
      (∫ x, g.reading η (fun j => ⇑(f j)) d L c x ∂Measure.pi (fun _ => cube)) =
        ∫ ω, (∏ i, ω (componentTest (c i) (f (c i)))) * Z ω ∂μ.toMeasure

structure Realized (g : Layout F u q) (η : Wide) (d : ℝ) (Y : A → Mass F u)
    (T : Reader A) (μ : FieldLaw 2) : Prop where
  total : ∑ a, Y a = Report.vacuum F u η
  pair : ∀ L Z, External g η d μ L Z → ∀ a,
    N.eval _ (Y a) L = ∫ ω, (T.law ω).mass a * Z ω ∂μ.toMeasure

structure Certified (g : Layout F u q) (η : Wide) (d : ℝ) (Y : A → Mass F u)
    (T : Reader A) : Prop where
  total : ∑ a, Y a = Report.vacuum F u η
  pair : ∀ μ L Z, External g η d μ L Z → ∀ a,
    N.eval _ (Y a) L = ∫ ω, (T.law ω).mass a * Z ω ∂μ.toMeasure

theorem Bounded.of_regular (h : FirstZero.RegularLaw μ) : Bounded q μ :=
  ⟨h.products,fun _ hf => Stress.Shear.Net.Law.memLp_exp h hf.compact⟩

theorem Certified.original (h : Certified g η d Y T) : Represents g η d Y T :=
  ⟨h.total,fun _ _ _ h' => h.pair _ _ _ ⟨.of_regular h'.regular,h'.moment,h'.pair⟩⟩

theorem Certified.realized (h : Certified g η d Y T) : Realized g η d Y T μ :=
  ⟨h.total,h.pair μ⟩

theorem External.vacuum (h : External g η d μ L Z) :
    N.eval _ (Report.vacuum F u η) L = ∫ ω, Z ω ∂μ.toMeasure := by
  have ht := h.pair 0 Fin.elim0 (fun _ => 0) (by simp)
  have he (x : Points 0) : g.diagram Fin.elim0 x =
      ⟨Placement.empty,Placement.valid_empty F u⟩ := by
    apply Subtype.ext
    rw [g.diagram_val _ (fun i => Fin.elim0 i)]
    exact congrArg (Sigma.mk 0) (Subsingleton.elim _ _)
  have hv (x : Points 0) : g.reading η (fun _ => ⇑(0 : RealTest)) d L Fin.elim0 x =
      N.eval _ (Report.vacuum F u η) L := by
    rw [Layout.reading,ite_eq_left (show Good q x from fun i => Fin.elim0 i),
      Fintype.prod_empty,one_mul,he]
    rfl
  simp only [hv,Fintype.prod_empty,one_mul,integral_const,probReal_univ,one_smul] at ht
  exact ht

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Letter.Period.Magnetic.Initial.Moving
end
