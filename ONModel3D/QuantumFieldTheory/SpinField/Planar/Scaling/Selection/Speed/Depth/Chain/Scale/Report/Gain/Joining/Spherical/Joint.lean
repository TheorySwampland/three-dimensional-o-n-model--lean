module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Visible.End.Local
public import Mathlib.Probability.IdentDistrib

/-! Collect all legs of a finite table into one joint observation. This permits nonlinear clipping before testing against an additional word. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window ProbabilityTheory
open scoped Classical

variable {ι : Type} [Fintype ι]

/-- All entries, including repeated legs, use the same field. -/
def entries (a : ι → Block) (ω : Field 2) (i : ι) : ℝ := (a i).value ω

theorem joint (a : ι → Block) (ha : ∀ i, (a i).good) (T : RealTest → RealTest)
    (ht : ∀ b : Block, b.good → SameLaw Q b.tests (b.map T).tests) :
    IdentDistrib (entries a) (entries fun i => (a i).map T) Q.toMeasure Q.toMeasure := by
  let J := Σ i, Fin (a i).n
  let e := Fintype.equivFin J
  let L : J → Fin 2 := fun z => (a z.1).l z.2
  let f : J → RealTest := fun z => (a z.1).f z.2
  let b : Block := ⟨Fintype.card J,L ∘ e.symm,f ∘ e.symm⟩
  have hb : b.good := fun k => ha _ _
  let X (c : Block) := fun (ω : Field 2) i => ω (c.tests i)
  have hm (c : Block) : Measurable (X c) :=
    Measurable.of_eval fun _ => (continuous_eval_const _).measurable
  have h : IdentDistrib (X b) (X (b.map T)) Q.toMeasure Q.toMeasure :=
    ⟨(hm _).aemeasurable,(hm _).aemeasurable,ht b hb⟩
  let F (z : Fin (Fintype.card J) → ℝ) := fun i => ∏ j : Fin (a i).n, z (e ⟨i,j⟩)
  have hf : Measurable F :=
    Measurable.of_eval fun _ => Finset.measurable_prod _ fun _ _ => measurable_pi_apply _
  have h₁ : F ∘ X b = entries a := by
    funext ω i
    simp only [Function.comp_apply,F,X,b,Block.tests,Equiv.symm_apply_apply]
    rfl
  have h₂ : F ∘ X (b.map T) = entries (fun i => (a i).map T) := by
    funext ω i
    simp only [Function.comp_apply,F,X,b,Block.map,Block.tests,Equiv.symm_apply_apply]
    rfl
  exact h₁ ▸ h₂ ▸ h.comp hf

variable {A : Table ι} {b : Block} {g : ℝ → ℝ}

theorem joint_table (ha : A.good) (T : RealTest → RealTest)
    (ht : ∀ b : Block, b.good → SameLaw Q b.tests (b.map T).tests) :
    IdentDistrib A.value (A.map T).value Q.toMeasure Q.toMeasure := by
  let F (z : ι → ℝ) := ∑ i, A.coeff i * z i
  have hf : Measurable F := Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_pi_apply _)
  exact (joint A.term ha T ht).comp hf

theorem joint_product (ha : A.good) (hb : b.good) (T : RealTest → RealTest)
    (ht : ∀ b : Block, b.good → SameLaw Q b.tests (b.map T).tests) (hg : Measurable g) :
    (∫ ω, g ((A.map T).value ω) * (b.map T).value ω ∂Q.toMeasure) =
      ∫ ω, g (A.value ω) * b.value ω ∂Q.toMeasure := by
  let a : Option ι → Block := fun i => Option.elim i b A.term
  have h : ∀ i, (a i).good := by
    rintro (_|i)
    · exact hb
    exact ha i
  let F (z : Option ι → ℝ) := g (∑ i, A.coeff i * z (some i)) * z none
  have hf : Measurable F :=
    (hg.comp (Finset.measurable_sum _ fun _ _ =>
      measurable_const.mul (measurable_pi_apply _))).mul (measurable_pi_apply _)
  exact ((joint a h T ht).comp hf).integral_eq.symm

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
