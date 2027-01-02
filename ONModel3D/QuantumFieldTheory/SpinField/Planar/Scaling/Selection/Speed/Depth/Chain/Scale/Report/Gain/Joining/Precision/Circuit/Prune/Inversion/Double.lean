module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Relative.Packet.Field.Plane.Vertex.Double.Cylinder
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Recovery.Strong.Exterior.Definition

/-! Kelvin substitution uses the same finite coordinate function on both sides and commutes with arbitrary finite products. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion

open Critical MeasureTheory Filter
open QFTInfra.Foundation (Point)
open QFTInfra.CFT (inversion)
open Equator.Rigid (normalizedLaw)
open Letter.Packet.Field
open Letter.Packet.Field.Plane.Vertex (Punctured offPole invertObservation invert_cylinder kelvin_test_support kelvin_joint_law)
open Recovery.Strong.Magnetic (record info info_le info_mono evaluate)
open Recovery.Strong.Exterior (Cylinder)
open Recovery.Layer.Match.Sphere (unit)
open Transformation.Vector (lift lift_inversion)
open Stress.Multiple.Expansion.Window (kelvin kelvin_acts)
open scoped RealInnerProductSpace Classical

variable {Q : FieldLaw 2} {Δ : ℝ} (s : Radial.System Q Δ)
    {X Y X' Y' : Field 2 → ℝ}

local notation "ρ" => ProbabilityMeasure.toMeasure (normalizedLaw Q)

def Doubles (Δ : ℝ) (X Y : Field 2 → ℝ) : Prop :=
  ∃ (n : ℕ) (f : Fin n → SpinTest 2), (∀ i, HasCompactSupport ⇑(f i)) ∧
    (∀ i, 0 ∉ tsupport ⇑(f i)) ∧
    ∃ g : (Fin n → ℝ) → ℝ, Measurable g ∧
      X = (fun ω => g (fun i => ω (f i))) ∧
      Y = (fun ω => g (fun i => ω (lift (kelvin Δ) (f i))))

theorem Doubles.of_finite {I : Type} [Fintype I] (f : I → SpinTest 2)
    (hf : ∀ i, HasCompactSupport ⇑(f i)) (h₀ : ∀ i, 0 ∉ tsupport ⇑(f i))
    (g : (I → ℝ) → ℝ) (hg : Measurable g) :
    Doubles Δ (fun ω => g fun i => ω (f i))
      (fun ω => g fun i => ω (lift (kelvin Δ) (f i))) := by
  let e := Fintype.equivFin I
  refine ⟨_,fun j => f (e.symm j),fun _ => hf _,fun _ => h₀ _,fun u => g (u ∘ e),
    hg.comp (Measurable.of_eval fun _ => measurable_pi_apply _),?_,?_⟩ <;>
    simp only [Function.comp_def,Equiv.symm_apply_apply]

theorem Doubles.mul (h : Doubles Δ X Y) (h' : Doubles Δ X' Y') :
    Doubles Δ (X*X') (Y*Y') := by
  obtain ⟨n,f,hf,h₀,g,hg,rfl,rfl⟩ := h
  obtain ⟨m,f',hf',h₀',g',hg',rfl,rfl⟩ := h'
  refine Doubles.of_finite (Sum.elim f f') ?_ ?_
    (fun u => g (u ∘ Sum.inl) * g' (u ∘ Sum.inr)) ?_
  · exact Sum.rec hf hf'
  · exact Sum.rec h₀ h₀'
  · exact (hg.comp (Measurable.of_eval fun _ => measurable_pi_apply _)).mul
      (hg'.comp (Measurable.of_eval fun _ => measurable_pi_apply _))

theorem Doubles.one (Δ : ℝ) : Doubles Δ 1 1 :=
  ⟨0,Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun _ => 1,measurable_const,rfl,rfl⟩

theorem Doubles.product {I : Type} {A : Finset I} {F G : I → Field 2 → ℝ}
    (h : ∀ i ∈ A, Doubles Δ (F i) (G i)) : Doubles Δ (∏ i ∈ A, F i) (∏ i ∈ A, G i) := by
  induction A using Finset.induction_on with
  | empty => rw [Finset.prod_empty, Finset.prod_empty]; exact one _
  | @insert i A hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (h i (Finset.mem_insert_self ..)).mul (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

include s in
theorem Doubles.mean (h : Doubles Δ X Y) :
    (∫ ω, X ω ∂ρ) = ∫ ω, Y ω ∂ρ := by
  obtain ⟨n,f,hf,h₀,g,hg,rfl,rfl⟩ := h
  have h₁ : Measurable (fun (ω : Field 2) i => ω (f i)) :=
    Measurable.of_eval fun i => (continuous_eval_const _).measurable
  have h₂ : Measurable (fun (ω : Field 2) i => ω (lift (kelvin Δ) (f i))) :=
    Measurable.of_eval fun i => (continuous_eval_const _).measurable
  have he := congrArg (fun ν : Measure (Fin n → ℝ) => ∫ u, g u ∂ν) (kelvin_joint_law s f hf h₀)
  change (∫ u, g u ∂(Measure.map (fun ω i => ω (f i)) ρ)) =
    ∫ u, g u ∂(Measure.map (fun ω i => ω (lift (kelvin Δ) (f i))) ρ) at he
  rwa [integral_map h₁.aemeasurable hg.aestronglyMeasurable,
    integral_map h₂.aemeasurable hg.aestronglyMeasurable] at he

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Speed.Depth.Chain.Scale.Report.Gain.Joining.Precision.Circuit.Prune.Inversion
end
