module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Ladder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Gap.Grading.Axis

/-!
# Quantization of a finite level of the flux Casimir

Only one axis has to preserve the finite level to obtain an initial
weight. All later ladder steps take place in the ambient algebra.
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading

namespace Action

variable {W : Type*} [AddCommGroup W] [Module ℝ W]
    {A : Action W} {B : Form W} {d p : ℝ} {x y : W}
variable {β t : ℝ}

theorem Radial.weight_of_casimir (hb : A.Radial B) (h : A.Law)
    (hx : x ≠ 0) (he : A.casimir x = β • x)
    (V : Submodule ℝ W) [FiniteDimensional ℝ V] (hxV : x ∈ V)
    (hT : ∀ v ∈ V, A.T 2 v ∈ V) :
    ∃ t, A.Weight β t := by
  let E := V ⊓ Module.End.eigenspace A.casimirMap β
  have hxE : x ∈ E := ⟨hxV,Module.End.mem_eigenspace_iff.mpr he⟩
  have hE (u : E) : A.casimir u = β • (u : W) :=
    Module.End.mem_eigenspace_iff.mp u.property.2
  have hmap (u : W) (hu : u ∈ E) : A.T 2 u ∈ E := by
    refine ⟨hT _ hu.1,Module.End.mem_eigenspace_iff.mpr ?_⟩
    have hcu : A.casimir u = β • u := hE ⟨u,hu⟩
    rw [casimirMap_apply,h.casimir_T,hcu,map_smul]
  let T : Module.End ℝ E := (A.T 2).restrict hmap
  have : Nontrivial E := ⟨⟨⟨x,hxE⟩,0,fun he => hx (congrArg Subtype.val he)⟩⟩
  obtain ⟨t,u,v,hu,hv,hn⟩ := (hb.toPositive.restrict E).skew_pair T
    (fun a b => hb.skew h 2 a b)
  exact ⟨t,u,v,hE u,hE v,congrArg Subtype.val hu,congrArg Subtype.val hv,
    hn.imp (fun hu he => hu (Subtype.ext he)) (fun hv he => hv (Subtype.ext he))⟩

theorem Radial.spin_of_casimir (hb : A.Radial B) (h : A.Law)
    (hx : x ≠ 0) (he : A.casimir x = β • x)
    (V : Submodule ℝ W) [FiniteDimensional ℝ V] (hxV : x ∈ V)
    (hT : ∀ i v, v ∈ V → A.T i v ∈ V) :
    ∃ m, A.Spin m x := by
  obtain ⟨t,ht⟩ := hb.weight_of_casimir h hx he V hxV (hT 2)
  obtain ⟨m,hm⟩ := ht.label hb h
  exact ⟨m,by unfold Spin; rw [he,hm]⟩


end Action

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Gap.Grading
end
