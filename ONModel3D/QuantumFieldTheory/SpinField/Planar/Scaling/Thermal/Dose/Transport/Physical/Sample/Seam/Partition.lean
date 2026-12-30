module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Regions
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam.Mask
import Mathlib.Geometry.Manifold.PartitionOfUnity
import Mathlib.Tactic.Linarith

/-! Decompose the seam using one fixed smooth partition of the
underlying vector test. Each piece lives on a face for which small
vacuum readings are negligible under the charged measure. -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam

open Critical Critical.Interaction Filter MeasureTheory QFTInfra.Foundation
open NonGaussian (betaChi)
open Thermal.Exclusion.Wall (vacuum Pair)
open Thermal.Exclusion.Wall.Separation (Annulus Window)
open Uniqueness (Realizes)
open scoped Topology BoundedContinuousFunction

variable {ι : Type} {l : Filter ι} {j : ι → ℕ} {u : ℕ → ℕ}
    {ν : ProbabilityMeasure (SpinConfiguration 2)} {S : LatticeFamily}
    {p : RealTest} {M : FieldLaw 2} {t : ℝ}
    {v : SpinTest 2} {w : ℕ → SpinTest 2}

open scoped ContDiff Manifold
open Sample.Tilt (Halves)

def coordinate (k : Face) (x : QFTInfra.Foundation.Point 2) := if k.2 then x k.1 else -x k.1

def Side (k : Face) (g : Annulus t) := ∀ x, g.val x ≠ 0 → t/4 ≤ coordinate k x

private def patch (k : Face) := {x : QFTInfra.Foundation.Point 2 | 1/4 < coordinate k x}

private theorem patch_open (k : Face) : IsOpen (patch k) := by
  obtain ⟨i,_|_⟩ := k
  · exact isOpen_lt continuous_const (continuous_apply i).neg
  exact isOpen_lt continuous_const (continuous_apply i)

variable (g : Annulus 1)

private theorem cover : tsupport ⇑g.val ⊆ ⋃ k, patch k := by
  have ht : tsupport ⇑g.val ⊆ {x | 1/2 ≤ ‖x‖} :=
    closure_minimal (fun x hx => (g.property x hx).1) (isClosed_le continuous_const continuous_norm)
  intro x hx
  have hh : 1/2 ≤ ‖x‖ := ht hx
  by_contra hm
  have hz (k : Face) : coordinate k x ≤ 1/4 := le_of_not_gt fun he =>
    hm (Set.mem_iUnion.mpr ⟨k,he⟩)
  have hv : ‖x‖ ≤ 1/4 := by
    refine (pi_norm_le_iff_of_nonneg (by norm_num : (0:ℝ) ≤ 1/4)).mpr fun i => ?_
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨neg_le.mp (hz (i,false)),hz (i,true)⟩
  linarith

theorem partition :
    ∃ f : Face → Annulus 1, (∀ k, Side k (f k)) ∧ ∑ k, (f k).val = g.val := by
  obtain ⟨p,hp⟩ := SmoothPartitionOfUnity.exists_isSubordinate 𝓘(ℝ, QFTInfra.Foundation.Point 2)
    (isClosed_tsupport ⇑g.val) patch patch_open (cover g)
  let f (k : Face) := mask g (p k) (p k).contMDiff.contDiff
  refine ⟨f,?_,?_⟩
  · intro k x hx
    have hz : p k x ≠ 0 := fun h => hx (by change p k x • g.val x = 0; rw [h,zero_smul])
    exact le_of_lt (show (1:ℝ)/4 < coordinate k x from hp k (subset_tsupport _ hz))
  apply SchwartzMap.ext
  intro x
  have he (k : Face) : (f k).val x = p k x • g.val x := rfl
  simp only [sum_apply,he,← Finset.sum_smul]
  by_cases hx : g.val x = 0
  · rw [hx,smul_zero]
  rw [p.sum_finsupport' x (subset_tsupport _ hx) (Finset.subset_univ _),one_smul]

structure Division (g : Annulus t) (u v : ℕ → Annulus t) where
  piece : Face → ℕ → Annulus t
  side : ∀ k n, Side k (piece k n)
  thin : ∀ k, ∃ f, Thin f (fun n => (piece k n).val)
  sum : ∀ n, g.val = (u n).val + (v n).val + ∑ k, (piece k n).val

theorem divide : Nonempty (Division g (right g) (left g)) := by
  obtain ⟨f,hf,he⟩ := partition g
  refine ⟨⟨fun k => rest (f k),?_,fun k => ⟨_,thin (f k)⟩,?_⟩⟩
  · intro k n x hx
    exact hf k x fun hz => hx (by rw [rest,mask_apply,hz,smul_zero])
  intro n
  apply SchwartzMap.ext
  intro x
  have h₁ := congrArg (fun v : SpinTest 2 => v x) he
  simp only [sum_apply] at h₁
  simp only [sum_apply,add_apply,right,left,rest,mask_apply,← Finset.smul_sum,h₁]
  rw [← add_smul,← add_smul,show keep n x + drop n x + seam n x = 1 by unfold seam; ring,one_smul]

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Scaling.Thermal.Dose.Transport.Physical.Sample.Seam
end
