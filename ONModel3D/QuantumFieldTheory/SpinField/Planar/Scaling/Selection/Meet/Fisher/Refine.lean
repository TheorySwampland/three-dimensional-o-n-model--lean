module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher.Channel
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Orbit.Posterior

/-! Enlarging the input window leaves both the tested energy and
the overlap support unchanged. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher

open Reading Reference Finset
open scoped Classical

variable {A : Type} (a d : A) {U V W : Finset Site} {J : Finset (↥V)}
    {f : (↥V → A) → ℝ} (h : V ⊆ W)

def includeSite : ↥V ↪ ↥W :=
  ⟨fun i => ⟨i.val,h i.property⟩,fun _ _ he => Subtype.ext (congrArg (fun z : ↥W => z.val) he)⟩

theorem project_toggle (i : ↥V) (x : ↥W → A) :
    project h (toggle a d (includeSite h i) x) = toggle a d i (project h x) := by
  funext j
  change toggle a d (includeSite h i) x (includeSite h j) = _
  by_cases hj : j = i
  · subst j
    rw [at_site,at_site]
    rfl
  rw [away a d ((includeSite h).injective.ne hj),away a d hj]
  rfl

theorem refine_change (g : (↥V → A) → ℝ) (i : ↥V) :
    change (toggle a d (includeSite h i)) (g ∘ project h) =
      change (toggle a d i) g ∘ project h := by
  ext x
  simp only [change,Function.comp_apply,project_toggle]

theorem refine_local (hl : Local a d U J f) :
    Local a d U (J.map (includeSite h)) (f ∘ project h) := by
  intro i hi j hj hij x
  obtain ⟨s,hs,rfl⟩ := mem_map.mp hi
  obtain ⟨t,ht,rfl⟩ := mem_map.mp hj
  rw [refine_change,Function.comp_apply,Function.comp_apply,project_toggle]
  exact hl s hs t ht hij _

variable [Fintype A] [MeasurableSpace A] [MeasurableSingletonClass A]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {B : Reading.Tests A E} {q : Letters A} (Q : Sample B q)

include Q in
theorem refine_energy (J : Finset (↥V)) (g : (↥V → A) → ℝ) :
    energy (entries q W) (J.map (includeSite h)) (toggle a d) (g ∘ project h) =
      energy (entries q V) J (toggle a d) g := by
  rw [energy,energy,sum_map]
  refine sum_congr rfl fun i _ => ?_
  rw [cost,cost,refine_change,← Q.norm_expand,← Q.norm_expand,← B.expand_refine]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Meet.Fisher
