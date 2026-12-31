module

public import ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam.Split
import ONModel3D.StatisticalMechanics.PhaseDiagram.Length.Latitude
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise

/-! A real field of either sign is supported on the wall. One extra
unit of the axial profile on that same set absorbs the imaginary mark. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam

open LeeYang
open PhaseDiagram.Length (pole pole_apply norm_pole inner_pole)
open scoped InnerProductSpace

variable {I : Type*} [Fintype I] [DecidableEq I] {N : ℕ+} {a j : Fin N}
  {S : Finset I} {y : I} {b t : ℝ}

theorem split_wall (haj : a ≠ j) (hy : y ∈ S) (ht : |t| ≤ 1/4) :
    ∃ u v : Axis I N → ℝ, u ∈ causal I a ∧ v ∈ causal I a ∧
      u+v = beam (fun i => if i ∈ S then |b|+1 else 0) a ∧
      signal a (u-v) = wall a j S b y t := by
  let B (i : I) : SpinSpace N := if i ∈ S then b • pole j else 0
  have hb (i : I) : B i a = 0 := by
    by_cases h : i ∈ S <;> simp [B,h,pole_apply,haj]
  have hd (i : I) : ‖B i‖ + |(Pi.single y t : I → ℝ) i| ≤ if i ∈ S then |b|+1 else 0 := by
    by_cases h : i = y
    · subst i
      simpa [B,hy,norm_smul,norm_pole] using ht.trans (by norm_num : (1:ℝ)/4 ≤ 1)
    rw [Pi.single_eq_of_ne h]
    by_cases hi : i ∈ S <;> simp [B,hi,norm_smul,norm_pole]
  obtain ⟨u,v,hu,hv,he,hs⟩ := split hb hd
  refine ⟨u,v,hu,hv,he,funext fun σ => ?_⟩
  have hre : ∑ i, ⟪B i,(σ i).val⟫_ℝ = ∑ i ∈ S, b * bias i j σ := by
    rw [← Finset.univ_inter S,← Finset.sum_ite_mem]
    exact Finset.sum_congr rfl fun i _ => by
      by_cases hi : i ∈ S <;> simp [B,hi,real_inner_smul_left,inner_pole,bias]
  have him : projection (Pi.single y t) a σ = t * bias y a σ := by
    simp [projection,Pi.single_apply,ite_mul,bias]
  rw [hs,hre,him,wall]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.ShortArm.Beam
end
