module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Rotation.Point.Angle

/-! # Complex shear and real rotation of the shear parameter -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam

open QFTInfra.Foundation
open Shear (projection slide)
open Grid (turn)

variable {t j : Fin 3}

def moved (t j : Fin 3) (s : ℂ) (x : Point 2) (k : Fin 3) : ℂ :=
  if k = j then (x j:ℂ) + s * (x t:ℂ) else (x k:ℂ)

def turned (_h : t ≠ j) (θ : ℝ) (z : Fin 3 → ℂ) (k : Fin 3) : ℂ :=
  if k = t then (Real.cos θ:ℂ) * z t + (Real.sin θ:ℂ) * z j
  else if k = j then (Real.cos θ:ℂ) * z j - (Real.sin θ:ℂ) * z t
  else z k

theorem moved_first (h : t ≠ j) (s : ℂ) (x : Point 2) :
    moved t j s x t = (x t:ℂ) := ite_eq_right h

theorem moved_second (t j : Fin 3) (s : ℂ) (x : Point 2) :
    moved t j s x j = (x j:ℂ) + s * (x t:ℂ) := ite_eq_left rfl

theorem moved_other (t : Fin 3) (s : ℂ) (x : Point 2) {k : Fin 3} (hk : k ≠ j) :
    moved t j s x k = (x k:ℂ) := ite_eq_right hk

theorem turned_first (h : t ≠ j) (θ : ℝ) (z : Fin 3 → ℂ) :
    turned h θ z t = (Real.cos θ:ℂ) * z t + (Real.sin θ:ℂ) * z j := ite_eq_left rfl

theorem turned_second (h : t ≠ j) (θ : ℝ) (z : Fin 3 → ℂ) :
    turned h θ z j = (Real.cos θ:ℂ) * z j - (Real.sin θ:ℂ) * z t := by
  rw [turned, ite_eq_right h.symm, ite_eq_left rfl]

theorem turned_other (h : t ≠ j) (θ : ℝ) (z : Fin 3 → ℂ) {k : Fin 3}
    (hk : k ≠ t) (hk' : k ≠ j) : turned h θ z k = z k := by
  rw [turned, ite_eq_right hk, ite_eq_right hk']

theorem moved_real (t j : Fin 3) (s : ℝ) (x : Point 2) (k : Fin 3) :
    moved t j s x k = (slide t j s x k:ℂ) := by
  unfold moved slide
  split <;> simp

theorem turned_real (h : t ≠ j) (θ : ℝ) (x : Point 2) (k : Fin 3) :
    turned h θ (fun i => (x i:ℂ)) k = (turn (plane h θ) x k:ℂ) := by
  by_cases hk : k = t
  · rw [hk, turned_first, turn_plane_first]
    simp
  by_cases hk' : k = j
  · rw [hk', turned_second, turn_plane_second]
    simp
  rw [turned_other h θ _ hk hk', Shear.turn_other h θ _ hk hk']

theorem turned_moved_real (h : t ≠ j) (θ s : ℝ) (x : Point 2) (k : Fin 3) :
    turned h θ (moved t j s x) k = (turn (plane h θ) (slide t j s x) k:ℂ) := by
  rw [show moved t j s x = fun i => (slide t j s x i:ℂ) from funext (moved_real _ _ _ _)]
  exact turned_real h _ _ _

theorem moved_sub (t j : Fin 3) (s : ℂ) (y x : Point 2) :
    moved t j s y - moved t j s x = moved t j s (y-x) := by
  funext k
  simp only [Pi.sub_apply, moved, Complex.ofReal_sub]
  split <;> ring

theorem turned_sub (h : t ≠ j) (θ : ℝ) (y x : Fin 3 → ℂ) :
    turned h θ y - turned h θ x = turned h θ (y-x) := by
  funext k
  simp only [Pi.sub_apply, turned]
  split
  · ring
  split <;> ring

theorem moved_holo (t j : Fin 3) (x : Point 2) :
    Differentiable ℂ (fun s => moved t j s x) := by
  refine differentiable_pi.mpr fun k => ?_
  by_cases hk : k = j
  · simp only [hk,moved_second]
    exact (differentiable_id.mul_const _).const_add _
  simp only [moved_other _ _ _ hk]
  exact differentiable_const _

theorem turned_holo (h : t ≠ j) (θ : ℝ) : Differentiable ℂ (turned h θ) := by
  refine differentiable_pi.mpr fun k => ?_
  by_cases hk : k = t
  · simp only [hk,turned_first]
    exact ((differentiable_apply t).const_mul _).add ((differentiable_apply j).const_mul _)
  by_cases hk' : k = j
  · simp only [hk',turned_second]
    exact ((differentiable_apply j).const_mul _).sub ((differentiable_apply t).const_mul _)
  simp only [turned_other _ _ _ hk hk']
  exact differentiable_apply _

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Mesh.Rotation.Seam
end
