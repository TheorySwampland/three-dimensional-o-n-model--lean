module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare.Pull
public import Mathlib.LinearAlgebra.Dimension.Constructions

/-! Join the scalar coordinate to a prepared parameter chart. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare

open Filter
open scoped Topology

variable {ι : Type} [Fintype ι]

def pair (z : Option ι → ℝ) : (ι → ℝ) × ℝ := (fun i => z (some i),z none)

def tuple (x : (ι → ℝ) × ℝ) : Option ι → ℝ
  | none => x.2
  | some i => x.1 i

theorem pair_analytic : AnalyticAt ℝ (pair (ι := ι)) 0 :=
  (AnalyticAt.pi (fun i => coord (some i))).prod (coord none)

theorem tuple_analytic : AnalyticAt ℝ (tuple (ι := ι)) 0 := by
  apply AnalyticAt.pi
  rintro (_|i)
  · exact analyticAt_snd
  exact (coord i).comp_of_eq (f := Prod.fst) (x := (0 : (ι → ℝ) × ℝ)) analyticAt_fst rfl

theorem paired {f : (ι → ℝ) × ℝ → ℝ} (h : Prepared (f ∘ pair)) : Resolves f := by
  intro x hx
  have ht : Tendsto (tuple ∘ x) atTop (𝓝 0) := by
    have hz : tuple (ι := ι) 0 = 0 := funext fun i => by cases i <;> rfl
    simpa only [hz] using (tuple_analytic.continuousAt.tendsto.comp hx)
  have hp : Pull x (tuple ∘ x) pair id :=
    ⟨tendsto_id,ht,pair_analytic,rfl,Eventually.of_forall fun _ => rfl⟩
  exact hp.finish (by simp [Module.finrank_prod]) h

theorem prepared_fst {D : (ι → ℝ) → ℝ} (h : Prepared D) :
    Prepared (fun z : Option ι → ℝ => D (pair z).1) :=
  h.subst (π := fun z : Option ι → ℝ => (pair z).1)
    (AnalyticAt.pi (fun i => coord (some i))) rfl (fun i => Prepared.coord (some i))

theorem product {f : (ι → ℝ) × ℝ → ℝ} {D : (ι → ℝ) → ℝ} (n : ℕ)
    (h : Prepared D) (ha : AnalyticAt ℝ f 0) (hz : f 0 ≠ 0) :
    Resolves (fun x : (ι → ℝ) × ℝ => D x.1 * (x.2^n * f x)) :=
  paired ((prepared_fst h).mul (((Prepared.coord none).pow n).mul
    (Prepared.unit (ha.comp_of_eq pair_analytic rfl) hz)))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Residue.Prepare
end
