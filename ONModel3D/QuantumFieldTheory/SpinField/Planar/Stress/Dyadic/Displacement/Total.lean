module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Displacement.Taylor
public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Root.Definition

/-!
# Moments of the array of cell updates
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open Mesh.Root (shiftSum total first)
open QFTInfra.LatticeMaximalCorrelation (shift_sum shift_smul)

variable {W : Site → Observable}

theorem total_support (hW : ∀ u ∈ box r, InBox ν r (W u)) :
    InBox ν r (total r W) := InBox.sum hW

theorem first_support (hW : ∀ u ∈ box r, InBox ν r (W u)) (i : Fin 3) :
    InBox ν r (first r W i) := InBox.sum fun u hu => (hW u hu).smul _

theorem linearPart_sum (r : ℕ) (W : Site → Observable) :
    ∑ u ∈ box r, linearPart u (W u) = ∑ i : Fin 3, incr (step i) (first r W i) := by
  unfold linearPart first
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [incr, shift_sum, shift_smul, smul_sub, Finset.sum_sub_distrib]

theorem decompose (r : ℕ) (W : Site → Observable) :
    shiftSum r W = total r W + (∑ i : Fin 3, incr (step i) (first r W i)) +
      ∑ u ∈ box r, remainder u (W u) := by
  rw [← linearPart_sum]
  unfold shiftSum total
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => ?_
  change shift u (W u) = _
  unfold remainder
  abel

/-- Group the first-order terms before taking the mirror norm. -/
theorem decompose_le (hν : IsFreeBoundaryState betaChi ν)
    (hW : ∀ u ∈ box r, InBox ν r (W u)) (hr : 0 < r) (hs : r+r ≤ s) :
    mirror ν (shiftSum r W) s ≤ mirror ν (total r W) s +
      (∑ i : Fin 3, mirror ν (incr (step i) (first r W i)) s) +
      ∑ u ∈ box r, mirror ν (remainder u (W u)) s := by
  have h₀ : InBox ν s (total r W) := (total_support hW).enlarge (by omega)
  have h₁ (i) (_ : i ∈ Finset.univ) :
      InBox ν s (incr (step i) (first r W i)) :=
    ((first_support hW i).difference hν i).enlarge (by omega)
  have h₂ (u) (hu : u ∈ box r) : InBox ν s (remainder u (W u)) :=
    ((hW u hu).remainder hν hr hu).enlarge hs
  rw [decompose]
  refine (add_le hν (h₀.add (InBox.sum h₁)) (InBox.sum h₂)).trans ?_
  exact add_le_add ((add_le hν h₀ (InBox.sum h₁)).trans
    (add_le_add le_rfl (sum_le hν h₁))) (sum_le hν h₂)

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
