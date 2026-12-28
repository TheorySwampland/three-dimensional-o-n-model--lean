module

public import ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Dyadic.Transfer.Cut
public import MaximalCorrelation.Shift
public import ONModel3D.QuantumFieldTheory.SpinField.NonGaussian.Threshold.Axis
public import ONModel3D.QuantumFieldTheory.SpinField.Critical.ContactShell

/-!
# Finite supports of translated square-integrable readings
-/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement

open Critical NonGaussian MeasureTheory
open QFTInfra.LatticeMaximalCorrelation (IsLocalL2 shift incr shift_zero shift_sub shift_shift)
open Shell (mirror mirror_nonneg)

variable {ν : ProbabilityMeasure (SpinConfiguration 2)} {X Y : Observable} {r s : ℕ}

open StatisticalMechanics.PhaseDiagram.Pressure (box_mem_iff)

/-- Unit step in the selected coordinate. -/
def step (i : Fin 3) : Site := Pi.single i 1

@[simp] theorem step_self (i : Fin 3) : step i i = 1 := by simp [step]

@[simp] theorem step_other {i j : Fin 3} (h : i ≠ j) : step i j = 0 := by
  simp [step, Pi.single_eq_of_ne (Ne.symm h)]

theorem step_mem (i : Fin 3) : step i ∈ box 1 := by
  rw [box_mem_iff]
  intro j
  by_cases h : i = j
  · subst j
    simp
  · simp [step_other h]

theorem origin_mem (r : ℕ) : (0 : Site) ∈ box r := mem_box_norm.mpr (by simp)

theorem add_mem {u v : Site} (hu : u ∈ box r) (hv : v ∈ box s) : u + v ∈ box (r + s) := by
  rw [mem_box_norm, Nat.cast_add]
  exact (norm_add_le _ _).trans (add_le_add (mem_box_norm.mp hu) (mem_box_norm.mp hv))

theorem coord_le {u : Site} (hu : u ∈ box r) (i : Fin 3) :
    -(r : ℤ) ≤ u i ∧ u i ≤ (r : ℤ) :=
  (box_mem_iff _ _).mp hu i

abbrev InBox (ν : ProbabilityMeasure (SpinConfiguration 2)) (r : ℕ) (X : Observable) : Prop :=
  IsLocalL2 ν.toMeasure (box r : Set Site) X

theorem InBox.enlarge (hX : InBox ν r X) (h : r ≤ s) : InBox ν s X :=
  hX.mono (fun _ hx => mem_box_norm.mpr ((mem_box_norm.mp hx).trans (by exact_mod_cast h)))

theorem InBox.move (hX : InBox ν r X) (hν : IsFreeBoundaryState betaChi ν)
    {u : Site} (hu : u ∈ box s) : InBox ν (r + s) (shift u X) := by
  apply (hX.shift_image (Threshold.reflected hν).1 u).mono
  rintro _ ⟨x,hx,rfl⟩
  change u + x ∈ box (r + s)
  rw [add_comm u x]
  exact add_mem hx hu

theorem InBox.difference (hX : InBox ν r X) (hν : IsFreeBoundaryState betaChi ν) (i : Fin 3) :
    InBox ν (r + 1) (incr (step i) X) :=
  (hX.move hν (step_mem i)).sub (hX.enlarge (by omega))

theorem InBox.sum {ι : Type*} {S : Finset ι} {F : ι → Observable}
    (hF : ∀ i ∈ S, InBox ν r (F i)) : InBox ν r (∑ i ∈ S, F i) := by
  refine ⟨?_, memLp_finsetSum' S fun i hi => (hF i hi).memLp, ?_⟩
  · simpa only [← Finset.sum_apply] using
      S.measurable_sum (f := F) fun i hi => (hF i hi).measurable
  · intro σ τ hστ
    simp only [Finset.sum_apply]
    exact Finset.sum_congr rfl fun i hi => (hF i hi).dependsOn hστ

end QFTModel.ONModel3D.QuantumFieldTheory.SpinField.Planar.Stress.Fixed.Construction.Displacement
end
