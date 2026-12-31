module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Product
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement.Spin
import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heat.Four

/-! The spin difference estimate transfers to the dipole with the same observer
and the same bond at both positions. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement

open StatisticalMechanics StatisticalMechanics.PhaseDiagram
open Critical Filter Stress
open Stress.Fixed (Observable)
open Stress.Fixed.Construction.Mesh.Root.Pulse.Far
open Heat (cosine)

variable {β N A B D : ℝ} {r R : ℕ} {x y z u v : Site} {l : Observable → ℝ}
    {H : Observable}

def read (l : Observable → ℝ) (x y z : Site) (H : Observable) (u v : Site) :=
  l (fun σ => cosine (dipole (x+u) (y+v)) σ *
    H (QFTInfra.Lattice.MaximalCorrelation.translate z σ))

private theorem read_eq (hl : Reader β R l) (hH : Continuous H) (x y z u v : Site) :
    read l x y z H u v =
      ∑ j : Fin 2, l (term x y z (field u j) (field v j) H) := by
  have he (σ) : cosine (dipole (x+u) (y+v)) σ =
      ∑ j : Fin 2, (σ (x+u)).val j * (σ (y+v)).val j := by
    have h := Heat.Kernel.dot (x+u,y+v) σ
    rw [Heat.Kernel.realPair_eq] at h
    exact h
  have ht := hl.sum Finset.univ (fun _ => (1:ℝ))
    (fun j => term_continuous x y z (continuous_field u j) (continuous_field v j) hH)
  simp only [one_mul] at ht
  simp only [read,he,Finset.sum_mul]
  exact ht

theorem Product.bound (hl : Reader β R l) (h : Product β r x y z l N)
    (hH : Price β r H D) (hu : ∀ j, Price β r (field u j) A)
    (hv : ∀ j, Price β r (field v j) A) :
    |read l x y z H u v| ≤ 2*N*A^2*D := by
  rw [read_eq hl hH.cont,Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (h (hu 0) (hv 0) hH)
    (h (hu 1) (hv 1) hH)).trans_eq (by ring))

theorem Product.change (hl : Reader β R l) (h : Product β r x y z l N)
    (hH : Price β r H D) (h₀ : ∀ j, Price β r (field 0 j) A)
    (hu : ∀ j, Price β r (field u j) A)
    (h₁ : ∀ j, Price β r (field 0 j - field u j) B)
    (h₂ : ∀ j, Price β r (field 0 j - field v j) B) :
    |read l x y z H 0 0 - read l x y z H u v| ≤ 4*N*A*B*D := by
  have one (j : Fin 2) :
      |l (term x y z (field 0 j) (field 0 j) H) -
       l (term x y z (field u j) (field v j) H)| ≤ 2*N*A*B*D := by
    have he : term x y z (field 0 j) (field 0 j) H - term x y z (field u j) (field v j) H =
        term x y z (field 0 j - field u j) (field 0 j) H +
        term x y z (field u j) (field 0 j - field v j) H := by
      funext σ
      simp only [term,Pi.sub_apply,Pi.add_apply]
      ring
    rw [← hl.sub (term_continuous _ _ _ (continuous_field _ _) (continuous_field _ _) hH.cont)
        (term_continuous _ _ _ (continuous_field _ _) (continuous_field _ _) hH.cont),he,
      hl.add _ _ (term_continuous _ _ _ (h₁ j).cont (h₀ j).cont hH.cont)
        (term_continuous _ _ _ (hu j).cont (h₂ j).cont hH.cont)]
    exact (abs_add_le _ _).trans ((add_le_add (h (h₁ j) (h₀ j) hH)
      (h (hu j) (h₂ j) hH)).trans_eq (by ring))
  rw [read_eq hl hH.cont,read_eq hl hH.cont,← Finset.sum_sub_distrib,Fin.sum_univ_two]
  exact (abs_add_le _ _).trans ((add_le_add (one 0) (one 1)).trans_eq (by ring))

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Heated.Rigid.Local.Placement
end
