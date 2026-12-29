module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report.Project

/-! Record two independent choices of a public table on one
underlying spin sample. The two extra channels are shared. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report

open Critical MeasureTheory Filter QFTInfra.Foundation Stress
open Stress.Fixed.Construction Stress.Fixed.Construction.Mesh
open Stress.Shear.Net.Law.Limit (Key Data Recording Motion project vector)
open scoped Topology

variable {I : Type}

def branch (b : Bool) (i : I) := (b,i)

def couple {E : Type} (X : Bool → Key I → E) : Key (Bool × I) → E
  | .inl ((b,i),u,d) => X b (.inl (i,u,d))
  | .inr j => X false (.inr j)

theorem couple_restrict (X : Bool → Data I)
    (h : ∀ b j, X false (.inr j) = X b (.inr j)) (b : Bool) :
    restrict (branch b) (couple X) = X b := by
  funext k
  rcases k with ⟨i,a,d⟩ | j
  · rfl
  exact h b j

theorem couple_vector (X : Bool → Key I → RealTest) (ω : Field 2) :
    vector Shear.Net.Law.Limit.color (couple X) ω =
      couple (fun b => vector Shear.Net.Law.Limit.color (X b) ω) := by
  funext k
  rcases k with ⟨⟨b,i⟩,u,d⟩ | j <;> rfl

theorem couple_motion {X : ℕ → Bool → Key I → RealTest} {Y : Bool → Key I → RealTest}
    (h : ∀ b k, Motion (fun j => X j b k) (Y b k)) (k : Key (Bool × I)) :
    Motion (fun j => couple (X j) k) (couple Y k) := by
  rcases k with ⟨⟨b,i⟩,u,d⟩ | j
  · exact h b (.inl (i,u,d))
  exact h false (.inr j)

open NonGaussian Stress.Shear.Net.Law
variable [Fintype I] {ν : Grid.Law} {S : LatticeFamily} {z : Spacing → Spacing}
    {μ : FieldLaw 2} {e : ℕ → Spacing}

theorem recording (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S)
    (hl : HasFieldLimit atTop (fun j => law ν S z (e j)) μ)
    {X : ℕ → Bool → Key I → RealTest} {Y : Bool → Key I → RealTest}
    (h : ∀ b k, Motion (fun j => X j b k) (Y b k)) :
    Recording ν μ
      (fun j σ => couple (fun b => vector Limit.color (X j b) ((z (e j)).val • S (e j) σ)))
      (fun ω => couple (fun b => vector Limit.color (Y b) ω)) := by
  have ht := Limit.joint (fun j => FirstZero.law_regular hν hS z (e j)) hl Limit.color
    (g := fun j => couple (X j)) (f := couple Y) (couple_motion h)
  refine ⟨_,_,ht,?_,Eventually.of_forall fun j => ?_⟩
  · simp_rw [← couple_vector]
    exact Limit.project_preserving _ _ _
  simp_rw [← couple_vector]
  have hs : MeasurePreserving (fun σ => (z (e j)).val • S (e j) σ)
      ν.toMeasure (law ν S z (e j)).toMeasure := ⟨(lattice_scaled hS z _).1,rfl⟩
  exact (Limit.project_preserving _ _ _).comp hs

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Rigid.Special.Report
end
