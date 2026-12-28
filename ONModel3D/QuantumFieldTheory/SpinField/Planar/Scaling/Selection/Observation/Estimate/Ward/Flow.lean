module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Contact.Cut
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Adjoint

/-! # A compact solenoidal translation at each lattice insertion -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward

open Critical NonGaussian MeasureTheory Filter Stress.Fixed
open Equator.Trace.Difference (delta spike pair thicken loop frame)
open Stress.Fixed.Construction.Displacement renaming step → axisStep
open Stress.Fixed.Construction.Displacement (step_mem negative_mem step_self step_other origin_mem)

variable {n H M : ℕ} {x : Fin n → Site} {z y : Site}

/-- The skew part of the matrix of marked first moments generates a
compact lattice velocity. -/
def potential (a : Spacing) (H : ℕ) (z : Site) (j k : Fin 3) (y : Site) :=
  a.val * (z j : ℝ) / 4 * Contact.flux (H+2) k (y-z)

def localFlow (a : Spacing) (H : ℕ) (z : Site) (j : Fin 3) (y : Site) :=
  ∑ k, (delta k (potential a H z j k) y - delta k (potential a H z k j) y)

def flow (a : Spacing) (H : ℕ) (x : Fin n → Site) (j : Fin 3) (y : Site) :=
  ∑ i, localFlow a H (x i) j y

theorem near_delta (a : Spacing) (hy : y-z ∈ box (H+1)) (i j k : Fin 3) :
    delta i (potential a H z j k) y =
      if i = k then a.val * (z j : ℝ) / 2 else 0 := by
  have h₁ : y + axisStep i - z ∈ box (H+2) := by
    rw [show y + axisStep i - z = y-z + axisStep i by abel]
    exact Construction.Displacement.add_mem (r := H+1) (s := 1) hy (step_mem i)
  have h₂ : y - axisStep i - z ∈ box (H+2) := by
    rw [show y - axisStep i - z = y-z + -axisStep i by abel]
    exact Construction.Displacement.add_mem (r := H+1) (s := 1) hy (negative_mem i)
  change potential a H z j k (y + axisStep i) -
    potential a H z j k (y - axisStep i) = _
  simp only [potential,Contact.flux,Contact.cut_one (by omega : 0 < H+2) h₁,
    Contact.cut_one (by omega : 0 < H+2) h₂,one_mul,Pi.sub_apply,Pi.add_apply,
    Int.cast_add,Int.cast_sub]
  by_cases he : i = k
  · subst k
    rw [step_self,Int.cast_one,ite_eq_left rfl]
    ring
  simp [he]

theorem local_near (a : Spacing) (hy : y-z ∈ box (H+1)) (j : Fin 3) :
    localFlow a H z j y = a.val * (z j : ℝ) := by
  simp only [localFlow,near_delta a hy,ite_true,Finset.sum_sub_distrib]
  simp
  ring

theorem local_far (a : Spacing) (hy : y-z ∉ box (2*(H+2)+1)) (j : Fin 3) :
    localFlow a H z j y = 0 := by
  refine Finset.sum_eq_zero fun k _ => ?_
  obtain ⟨hp,hm⟩ := Contact.inactive (by omega : 0 < H+2) hy k
  rw [show y-z+axisStep k = y+axisStep k-z by abel] at hp
  rw [show y-z-axisStep k = y-axisStep k-z by abel] at hm
  have he (i r) : delta k (potential a H z i r) y = 0 := by
    change potential a H z i r (y + axisStep k) - potential a H z i r (y - axisStep k) = _
    simp [potential,Contact.flux,hp,hm]
  rw [he,he,sub_zero]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Selection.Observation.Estimate.Ward
end
