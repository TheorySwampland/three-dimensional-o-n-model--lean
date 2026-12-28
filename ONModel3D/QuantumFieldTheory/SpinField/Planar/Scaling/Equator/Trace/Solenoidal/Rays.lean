module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal.Axial
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Source.Primitive

/-! The remaining axial work is a finite moment of the original
ray primitive, with no absolute-value sum over individual curls.
Truncating from a transverse face removes the endpoint exactly. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal

open Difference Critical
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticePoint)

variable (L : ℕ) (a : Spacing) (m : Motion) (D : Finset Site)

def rays : Finset Site :=
  (Finset.range (L + 1)).biUnion fun r => D.image (· - middle 1 r 0)

private theorem translate_sum {f : Site → ℝ} (hf : ∀ x ∉ D, f x = 0)
    (g : Site → ℝ) {r : ℕ} (hr : r ∈ Finset.range (L + 1)) :
    (∑ y ∈ D, g (y - middle 1 r 0) * f y) =
      ∑ x ∈ rays L D, g x * f (middle 1 r x) := by
  let d := middle 1 r 0
  have he (x : Site) : middle 1 r x = x + d := by simp [d, middle, endPoint, add_assoc]
  have hi : Function.Injective (fun y : Site => y - d) := by
    intro y z h
    exact add_right_cancel (show y + -d = z + -d from h)
  have hs : D.image (· - d) ⊆ rays L D :=
    fun _ hu => Finset.mem_biUnion.mpr ⟨r, hr, hu⟩
  refine Eq.trans ?_ (Finset.sum_subset hs ?_)
  · rw [Finset.sum_image hi.injOn]
    simp only [he, sub_add_cancel, zero_add]
  · intro x _ hm
    rw [he, hf _ (fun h => hm (Finset.mem_image.mpr
      ⟨x + d, h, add_sub_cancel_right _ _⟩)), mul_zero]

def stripMoment (F : Vector) : ℝ :=
  ∑ x ∈ rays L D, m.weight (latticePoint a.val x) * edge L x * scalar F 1 (L + 1) x

theorem traceSum_eq (F : Vector) (hf : ∀ x ∉ D, F 1 x = 0) :
    traceSum L a m D F = stripMoment L a m D F := by
  let w (x : Site) := m.weight (latticePoint a.val x)
  have hw (y : Site) (r : ℕ) : w (y - middle 1 r 0) = w y := by
    cases m <;> simp [w, Motion.weight, latticePoint, middle, endPoint, step]
  have he (x : Site) :
      w x * edge L x * scalar F 1 (L + 1) x =
        3 * (∑ r ∈ Finset.range (L + 1), w x * edge L x * F 1 (middle 1 r x)) := by
    rw [scalar, primitive, ← Finset.mul_sum]
    ring

  change 3 * (∑ y ∈ D, w y * count L y * F 1 y) =
    ∑ x ∈ rays L D, w x * edge L x * scalar F 1 (L + 1) x
  simp only [he, ← Finset.mul_sum]
  congr 1
  simp only [count, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm, Finset.sum_comm (s := rays L D)]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← translate_sum L D hf (fun x => w x * edge L x) hr]
  simp only [hw]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Equator.Trace.Solenoidal
end
