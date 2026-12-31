module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Spherical.Observable

/-! The same clipped vector admits uniformly bounded representatives in all interior and exterior spaces. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining

namespace Spherical

open Critical MeasureTheory QFTInfra.Foundation Stress
open Critical.Interaction (Kernel)
open Stress.Shear.Net
open scoped RealInnerProductSpace

variable {Q : FieldLaw 2} {K : Kernel 2} {Δ : ℝ}

open Multiple.Expansion.Window ProbabilityTheory Filter
open Network.Flow.Cut (clip abs_clip measurable_clip)

variable {ι : Type} [Fintype ι] {A : Table ι} {g : ℝ → ℝ}
    {G : Reference.Source} {v : Hall K Δ} {L : ℝ}

private theorem representative {X Y : Field 2 → ℝ} {P : Ambient Q}
    (h : IdentDistrib X Y Q.toMeasure Q.toMeasure)
    (hp : P =ᵐ[Q.toMeasure] Y) (hx : ∀ ω, |X ω| ≤ L) :
    ∃ Z : Field 2 → ℝ, P =ᵐ[Q.toMeasure] Z ∧ ∀ ω, |Z ω| ≤ L := by
  have hL := (abs_nonneg _).trans (hx 0)
  refine ⟨fun ω => clip L (Y ω),hp.trans ?_,fun _ => abs_clip hL _⟩
  have hy := h.ae_snd (p := fun x => |x| ≤ L)
    (measurableSet_le measurable_id.abs measurable_const) (.of_forall hx)
  filter_upwards [hy] with ω hω
  obtain ⟨h₁,h₂⟩ := abs_le.mp hω
  exact (show clip L (Y ω) = Y ω by rw [clip,min_eq_right h₂,max_eq_right h₁]).symm

variable (s : Data Q K Δ) (hreg : Reference.Generates G Q)

include hreg

theorem reads_test (ha : A.valid) (hg : Measurable g)
    (hx : MemLp (g ∘ A.value) 2 Q.toMeasure) (hv : Reads Q A g v) :
    Test s (g ∘ A.value) v := by
  intro L hL r
  obtain ⟨hi,ho⟩ := placement_law s ha hg r
  have h₁ := hi.memLp_snd hx
  have h₂ := ho.memLp_snd hx
  let P : Inner Q 0 r := ⟨_,placed_inside hreg ha r hg h₁⟩
  let F : Outer s 0 r := ⟨_,placed_outside s hreg ha r hg h₂⟩
  have hp : (P : Ambient Q) =ᵐ[Q.toMeasure] g ∘ (A.place Δ r 0).value := h₁.coeFn_toLp
  have hf : (F : Ambient Q) =ᵐ[Q.toMeasure] g ∘ ((A.invert Δ).place Δ r 0).value :=
    h₂.coeFn_toLp
  obtain ⟨X,hX,hX'⟩ := representative hi hp hL
  obtain ⟨Y,hY,hY'⟩ := representative ho hf hL
  exact ⟨⟨P,X,reads_unique s (inner_reads s ha hg P hp) hv,hX,hX'⟩,
    ⟨F,Y,reads_unique s (outer_reads s ha hg F hf) hv,hY,hY'⟩⟩

omit hreg [Fintype ι] in
theorem unit_table (A : Table ι) (Δ : ℝ) : A.place Δ unitWidth 0 = A := by
  have he : (A.place Δ unitWidth 0).term = A.term := funext fun i => Block.place_id _ _
  exact congrArg (fun a => Table.mk a A.coeff) he

theorem unit_read (ha : A.valid) (hg : Measurable g)
    (hx : MemLp (g ∘ A.value) 2 Q.toMeasure) :
    ∃ P : Inner Q 0 unitWidth, (P : Ambient Q) =ᵐ[Q.toMeasure] g ∘ A.value ∧
      Reads Q A g (inward s 0 unitWidth P) := by
  have hp : hx.toLp _ ∈ Inner Q 0 unitWidth :=
    region_le (products hreg) 0 unitWidth (fun y hy => by rw [sub_zero]; exact hy.2)
      (support_lp hreg hx (hg.comp (local_value ha.region)))
  refine ⟨⟨_,hp⟩,hx.coeFn_toLp,inner_reads s ha hg _ ?_⟩
  rw [unit_table]
  exact hx.coeFn_toLp

end Spherical

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining
end
