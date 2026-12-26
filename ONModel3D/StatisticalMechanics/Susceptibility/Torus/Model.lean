module

public import ONModel3D.StatisticalMechanics.Susceptibility.Torus.Frame
public import ONModel3D.StatisticalMechanics.Susceptibility.Probe.Basic

/-! A constant field on the torus recovers the translated transverse kernel. -/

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
variable {i j k : Fin N}

def homogeneous (i j k : Fin N) (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hβ : 0 < β) :
    Data N β where
  β := β
  i := i
  j := j
  k := k
  w := 0
  pos := hβ
  upper := le_rfl
  ij := hij
  ik := hik
  jk := hjk
  free_i := rfl
  free_j := rfl
  free_k := rfl
  background := Or.inl rfl

theorem homogeneous_T (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hβ : 0 < β) (h : ℝ)
    (x y : Cube L) :
    (frame (homogeneous i j k hij hik hjk hβ) L).T (fun _ => h) x y =
      torusKernel i j β h (project L) (y-x) := by
  rw [← kernel_shift, kernel, act_eq]
  change LeeYang.mean (graphAction Prod.fst (Large.target (project L)) (fun _ => β)
    (0 + profile i (fun _ => h)) 0) _ = _
  rw [zero_add]
  rfl

theorem sum_translate (x : Cube L) (F : Cube L → ℝ) : (∑ y, F (y - x)) = ∑ z, F z :=
  (Equiv.subRight x).sum_comp F

theorem homogeneous_m (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k) (hβ : 0 < β) (h : ℝ)
    (x : Cube L) :
    (frame (homogeneous i j k hij hik hjk hβ) L).m (fun _ => h) x =
      h * ∑ z, torusKernel i j β h (project L) z := by
  rw [Probe.ward, ← mul_sum]
  simp only [homogeneous_T]
  rw [sum_translate]

end QFTModel.ONModel3D.StatisticalMechanics.Susceptibility.Torus
end
