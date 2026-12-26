module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero.Generator
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Cluster
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Deficit
import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Result

/-! A single known non-Gaussian subsequence supplies a strict cluster
law in any nonzero probe unit. The same positive scalar transfers all
directions and all quartets at once. -/

public section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero

open Critical Critical.Interaction NonGaussian Filter MeasureTheory
open Collision (State)
open scoped Topology

theorem strict_cluster {ν : State} {S : LatticeFamily} {p : RealTest}
    (hν : IsFreeBoundaryState betaChi ν) (hS : IsRawField S) (hp : p ≠ 0) :
    ∃ μ ∈ clusterLaws ν S p, ∀ e : SpinSpace 2, ‖e‖ = 1 →
      ∀ f : Fin 4 → RealTest, IsQuartet f → fourthCumulant μ e f < 0 := by
  obtain ⟨ν',F,a,ρ,_,_,_,hν',hF,_,hf,hρ,_,_,_,hd⟩ := exists_non_gaussian_xy_limit
  have he := StatisticalMechanics.free_unique hν' hν
  subst ν'
  let z := varianceUnit ν (Mesh.input_of_free hν).positive.twoPoint_nonneg
  have hbox := Mesh.normalized_of_lattice (lattice_scaled hS z)
  have hw : Tendsto (fun j => law ν S z (a j)) atTop (𝓝 ρ) := by
    refine hρ.convergence.1.congr fun j => ?_
    exact congrArg (fun G => ν.map G) (Mesh.normalized_eq hF hbox (hf j))
  have hn : ρ.toMeasure ≠ Measure.dirac (0 : Field 2) := by
    intro hz
    have hx := hρ.nondegenerate.2 0 p hp
    rw [hz, integral_dirac] at hx
    simp at hx
  obtain ⟨μ,hm,hs⟩ := competing_cluster hν hS hp (η := ρ) ⟨hn,z,a,hρ.mesh,hw⟩
  refine ⟨μ,hm,?_⟩
  obtain ⟨c,rfl⟩ := hs.symm
  intro e he f hf
  rw [fourthCumulant_map_smul]
  exact mul_neg_of_pos_of_neg (pow_pos c.property 4) (hd e he f hf).2.1

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.FirstZero
