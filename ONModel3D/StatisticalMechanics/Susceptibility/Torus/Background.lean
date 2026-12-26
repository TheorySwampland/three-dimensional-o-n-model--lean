module

public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Model
public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Diagonal

/-! Separate the transverse test plane from a homogeneous field. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus

open Finset MeasureTheory PhaseDiagram
open PhaseDiagram.Threshold (Side Cube project)
open FixedCenter
open Stiffness.Slab (profile torusKernel fieldKernel)
open ExternalField.Decay (graphAction)

variable {N : ℕ+} {D β : ℝ} {L : Side}

open Stiffness.Slab (kernel_shift kernel act_eq)

variable {i j k l : Fin N} {h : ℝ}

structure Axes (i j k l : Fin N) : Prop where
  ij : i ≠ j
  ik : i ≠ k
  il : i ≠ l
  jk : j ≠ k
  jl : j ≠ l
  kl : k ≠ l
  size : 5 ≤ N.val

def background (B : Axes i j k l) (hβ : 0 < β) (hh : h ∈ Set.Ioc (0:ℝ) 1) :
    Data N β where
  β := β
  i := k
  j := j
  k := l
  w c := if c = i then h else 0
  pos := hβ
  upper := le_rfl
  ij := B.jk.symm
  ik := B.kl
  jk := B.jl
  free_i := ite_eq_right B.ik.symm
  free_j := ite_eq_right B.ij.symm
  free_k := ite_eq_right B.il.symm
  background := Or.inr ⟨i,h,B.ik,B.ij,B.il,B.size,hh.1.le,hh.2,rfl⟩

theorem background_K (B : Axes i j k l) (hβ : 0 < β) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (x y : Cube L) :
    (frame (background B hβ hh) L).K x y = torusKernel i j β h (project L) (y-x) := by
  rw [← kernel_shift, kernel, act_eq]
  have e : profile k (0 : Cube L → ℝ) = 0 := by ext; simp [profile]
  change LeeYang.mean (graphAction Prod.fst (Large.target (project L)) (fun _ => β)
    (profile i (fun _ => h) + profile k 0) 0) _ = _
  rw [e, add_zero]
  rfl

theorem background_row (B : Axes i j k l) (hβ : 0 < β) (hh : h ∈ Set.Ioc (0:ℝ) 1)
    (x : Cube L) :
    (∑ y, (frame (background B hβ hh) L).K x y) = ∑ z, torusKernel i j β h (project L) z := by
  simp only [background_K]
  rw [sum_translate]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus
end
