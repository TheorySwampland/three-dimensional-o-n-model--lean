module

public import ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Floor

/-! Two double labels have at most the product of their masses, for every outer window. The
slope of a label decreases when further labels are added, replica/coefficient.md (1). -/

@[expose] public section
noncomputable section
namespace QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double

open MeasureTheory
open Duration (Window unit unit_nonneg)
open Threshold (BoundaryState)
open Decay.Graph.State (mass)

variable {N : ℕ+} {i j : Fin N} {β : ℝ} {ν : ProbabilityMeasure (SpinConfiguration N)} {W : Window}

theorem pair_nonneg (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (P : Multiset Site) :
    0 ≤ mass i j ν W (P.map unit) :=
  mass_nonneg h hij hW fun g hg => by
    obtain ⟨x, -, rfl⟩ := Multiset.mem_map.mp hg
    exact unit_nonneg x

/-- The mass of two double labels is at most the product of the two masses. -/
theorem pair_le (h : BoundaryState β ν) (hij : i ≠ j) (hW : 0 ≤ W) (y y' : Site) :
    mass i j ν W {unit y, unit y, unit y', unit y'} ≤
      mass i j ν W {unit y, unit y} * mass i j ν W {unit y', unit y'} := by
  have hu := unit_nonneg y
  have hu' := unit_nonneg y'
  set A := mass i j ν W {unit y', unit y'}
  set B := mass i j ν W (unit y ::ₘ {unit y', unit y'})
  set Cc := mass i j ν W {unit y, unit y, unit y', unit y'}
  have hP' : ∀ g ∈ ({unit y', unit y'} : Multiset Window), 0 ≤ g := by
    intro g hg
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> exact hu'
  have hPy : ∀ g ∈ ({unit y} : Multiset Window), 0 ≤ g := by
    intro g hg
    rw [Multiset.mem_singleton] at hg
    exact hg ▸ hu
  have hB0 : 0 ≤ B := mass_nonneg h hij hW (Multiset.forall_mem_cons.mpr ⟨hu, hP'⟩)
  have hA0 : 0 ≤ A := mass_nonneg h hij hW hP'
  have hC0 : 0 ≤ Cc := mass_nonneg h hij hW (by
    intro g hg
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl | rfl | rfl <;> assumption)
  have hy0 : 0 ≤ mass i j ν W {unit y, unit y} := mass_nonneg h hij hW (by
    intro g hg
    simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
    rcases hg with rfl | rfl <;> exact hu)
  have eC : Cc = mass i j ν W (unit y ::ₘ ({unit y', unit y'} + {unit y})) := by
    simp only [Cc]
    congr 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  have eB : B = mass i j ν W ({unit y', unit y'} + {unit y}) := by
    simp only [B]
    congr 1
    simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
    abel
  rcases hA0.eq_or_lt with hA | hA
  · -- no mass of the second pair
    have : Cc = 0 := by
      by_contra hne
      have hpos := mass_base_pos h hij hW (P := {unit y, unit y}) (Q := {unit y', unit y'})
        (by
          intro g hg
          simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hg
          rcases hg with rfl | rfl <;> exact hu) hP' (by
          refine lt_of_le_of_ne hC0 (Ne.symm ?_)
          convert hne using 2
          simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add]
          abel)
      exact hpos.ne' hA.symm
    rw [this, ← hA, mul_zero]
  · have h1 := (base_loss h hij hW hu hP' (Q := 0) (by simp) (by rwa [add_zero])).1
    rw [mass_zero, div_one] at h1
    simp only [add_zero] at h1
    change B / A ≤ mass i j ν W {unit y} at h1
    rcases hB0.eq_or_lt with hB | hB
    · have : Cc = 0 := by
        by_contra hne
        have hpos := mass_base_pos h hij hW (P := {unit y}) (Q := unit y ::ₘ {unit y', unit y'})
          hPy (Multiset.forall_mem_cons.mpr ⟨hu, hP'⟩) (by
            refine lt_of_le_of_ne hC0 (Ne.symm ?_)
            convert hne using 2
            simp only [Multiset.insert_eq_cons, ← Multiset.singleton_add])
        exact hpos.ne' hB.symm
      rw [this]
      positivity
    · have h2 := (base_loss h hij hW hu hP' hPy (by rw [← eB]; exact hB)).1
      rw [← eC, ← eB] at h2
      rcases (mass_nonneg h hij hW hPy).eq_or_lt with h0 | h0
      · rw [← h0, div_zero] at h2
        have : Cc ≤ 0 := by
          have := (div_le_iff₀ hB).mp h2
          linarith
        nlinarith
      · have h3 := (div_le_iff₀ hB).mp h2
        have h4 := (div_le_iff₀ hA).mp h1
        calc Cc ≤ mass i j ν W (unit y ::ₘ {unit y}) / mass i j ν W {unit y} * B := h3
          _ ≤ mass i j ν W (unit y ::ₘ {unit y}) / mass i j ν W {unit y} *
              (mass i j ν W {unit y} * A) :=
            mul_le_mul_of_nonneg_left h4 (div_nonneg (mass_nonneg h hij hW
              (Multiset.forall_mem_cons.mpr ⟨hu, hPy⟩)) h0.le)
          _ = _ := by
            rw [div_mul_eq_mul_div, mul_comm (mass i j ν W {unit y}) A, ← mul_assoc,
              mul_div_assoc, div_self h0.ne', mul_one]
            rfl

end QFTModel.ONModel3D.StatisticalMechanics.PhaseDiagram.Decay.Backward.Double
end
