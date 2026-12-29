module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Bundle
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Shear.Net.Law.Limit.Map

/-! # Reading a report through its marginal

The projection sends signal and velocity coordinates through the
same site map, and retains the two outside coordinates. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Fixed.Construction.Response.Root (Weight)
open Stress.Shear.Net.Law Stress.Fixed
open Stress.Shear.Net.Law.Limit (Data Key signal velocity read)
open scoped Topology OnePoint Classical

variable {I J : Type}

def restrict (e : J → I) (x : Data I) : Data J
  | .inl (i,b,c) => x (.inl (e i,b,c))
  | .inr t => x (.inr t)

theorem measurable_restrict (e : J → I) : Measurable (restrict e) := by
  apply Measurable.of_eval
  rintro (⟨i,b,c⟩ | t) <;> exact measurable_pi_apply _

variable {ρ : ProbabilityMeasure (Data I)} {σ : ProbabilityMeasure (Data J)} {e : J → I}

theorem controlled_restrict (h : MeasurePreserving (restrict e) ρ.toMeasure σ.toMeasure)
    {c B : ℝ} (hc : ∀ k, Posterior.Controlled ρ c B (fun x => x k)) :
    ∀ k, Posterior.Controlled σ c B (fun x => x k) := by
  intro k
  refine Limit.controlled_of_preserving h (measurable_pi_apply k) ?_
  rcases k with ⟨i,b,j⟩ | t
  · exact hc (.inl (e i,b,j))
  exact hc (.inr t)

variable [Fintype J]

theorem read_restrict (h : MeasurePreserving (restrict e) ρ.toMeasure σ.toMeasure)
    (n : ℕ) (i : Fin n → J) (b : Fin n → Posterior.Axis) (x : Data I) :
    read ρ e n i b x = read σ id n i b (restrict e x) := by
  have hm : Limit.Match ρ σ (restrict e)
      (fun u : J × Fin 2 => signal (e u.1,u.2)) (fun j => velocity (e j)) signal velocity :=
    ⟨h,fun _ => measurable_pi_apply _,fun _ _ _ => measurable_pi_apply _,
      fun _ _ => rfl,fun _ _ _ _ => rfl⟩
  exact (hm.mean_eq n i b x).symm

theorem root_restrict (h : MeasurePreserving (restrict e) ρ.toMeasure σ.toMeasure)
    (D : Grid.Table J) (M : ℝ) (w : Weight J) (x : Data I) :
    root ρ e D M w x = Limit.root σ D M w (restrict e x) := by
  simp only [root,Limit.root,layer,Limit.layer,read_restrict h]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
