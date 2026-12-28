module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Compare
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Projection.Gain.Fold.Align

/-!
# Centered and translated uniform magnetic windows
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold

open Critical NonGaussian MeasureTheory Filter
open Shell (mirror mirror_nonneg)
open scoped Topology ENNReal


open Displacement.Odd

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {n r s m : ℕ}
    {X Y : Observable}


open StatisticalMechanics (move mem_move)
open QFTInfra.LatticeMaximalCorrelation (shift)

variable {x y : Site} {l : ℕ}

def offset (l : ℕ) : Site := Pi.single 0 (l:ℤ)

theorem top_twice (i : Fin 2) (x : Site) : top i (top i x) = x := by
  unfold top
  split <;> simp

theorem top_mem (i : Fin 2) : top i x ∈ box r ↔ x ∈ box r := by
  unfold top
  split
  · exact M_mem
  · rfl

theorem top_add (i : Fin 2) (x y : Site) : top i (x+y) = top i x + top i y := by
  unfold top
  split
  · exact (Parity.axial 0).add x y
  · rfl

theorem top_injective (i : Fin 2) : Function.Injective (top i) :=
  Function.Involutive.injective (top_twice i)

theorem symm_leg (i : Fin 2) (x : Site) : symm (leg i x) = plus i x := rfl

theorem skew_leg (i : Fin 2) (x : Site) : skew (leg i (top i x)) = minus i x :=
  (minus_top i x).symm

theorem plus_top_eq (i : Fin 2) (x : Site) : plus i (top i x) = plus i x := by
  unfold top
  split <;> simp

def support (r l : ℕ) := move (offset l) (box r)

theorem support_iff : x ∈ support r l ↔ x - offset l ∈ box r := by
  simpa [support] using mem_move (Λ := box r) (offset l) (x-offset l)

theorem support_nonneg (hr : r ≤ l) (hx : x ∈ support r l) : 0 ≤ x 0 := by
  have hz := (coord_le (support_iff.mp hx) 0).1
  simp only [offset, Pi.sub_apply, Pi.single_eq_same] at hz
  omega

theorem mem_support (hx : x ∈ box r) (h : 0 ≤ x 0) : x ∈ support r r := by
  rw [support_iff, StatisticalMechanics.PhaseDiagram.Pressure.box_mem_iff]
  intro i
  have hi := coord_le hx i
  by_cases he : i = 0
  · subst i
    simp only [offset, Pi.sub_apply, Pi.single_eq_same]
    omega
  · simpa [offset, Pi.single_apply, he] using hi

def window (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (i : Fin 2) :=
  Signal.field (box r) (fun _ => (scale ν r)⁻¹) i

def side (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ) (i : Fin 2) :=
  shift (top i (offset l)) (window ν r i)

theorem side_eq (ν : ProbabilityMeasure (SpinConfiguration 2)) (r l : ℕ) (i : Fin 2) :
    side ν r l i = ∑ x ∈ support r l, (scale ν r)⁻¹ • leg i (top i x) := by
  funext ω
  rw [Finset.sum_apply]
  change (∑ x ∈ box r, (scale ν r)⁻¹ * (ω (top i (offset l) + x)).val i) = _
  refine Finset.sum_bij (fun x _ => offset l + top i x)
    (fun _ hx => (mem_move _ _).mpr ((top_mem _).mpr hx))
    (fun _ _ _ _ h => top_injective _ (add_left_cancel h)) ?_ ?_
  · intro x hx
    exact ⟨top i (x-offset l), (top_mem _).mpr (support_iff.mp hx),
      by rw [top_twice, add_sub_cancel]⟩
  · intro x _
    simp only [top_add, top_twice, Pi.smul_apply, smul_eq_mul, leg]

theorem scale_nonneg (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) :
    0 ≤ scale ν r := Real.sqrt_nonneg _

theorem side_compare (ν : ProbabilityMeasure (SpinConfiguration 2)) (hr : r ≤ l) (i : Fin 2) :
    Compare (side ν r l i) (side ν r l i) := by
  rw [side_eq]
  exact Compare.sum fun x hx => by
    have h := inv_nonneg.mpr (scale_nonneg ν r)
    constructor
    · rw [symm, flip_smul, ← smul_add, ← symm, symm_leg, plus_top_eq]
      exact .refl ((Positive.plus _ _).smul h)
    · rw [skew, flip_smul, ← smul_sub, ← skew, skew_leg]
      exact .refl ((Positive.minus _ _ (support_nonneg hr hx)).smul h)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement.Fold
end
