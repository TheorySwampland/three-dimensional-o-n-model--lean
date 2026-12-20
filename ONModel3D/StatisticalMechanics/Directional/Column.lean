module

public import ONModel3D.StatisticalMechanics.Directional.Agreement
public import ONModel3D.StatisticalMechanics.Directional.Path
public import ONModel3D.StatisticalMechanics.Directional.Telescope

/-! Replace the pinned endpoints one by one at the remaining neighbors
of a deleted site, ising-ii/random.md, lines 95–110. -/

public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

variable {N : ℕ+}

theorem pin_difference {U : Finset Site} {i : Site}
    (F : Boundary N → ℝ) (d : Site → ℝ) (b : Boundary N) (s t : Spin N)
    (hc : ∀ b b', Agrees (U.erase i) b b' → F b = F b')
    (h : ∀ j ∈ around U i, ∀ v : Boundary N,
      |F (Function.update v (j,i) s) - F (Function.update v (j,i) t)| ≤ d j) :
    |F (pin b i s) - F (pin b i t)| ≤ ∑ j ∈ around U i, d j := by
  let E := (around U i).image fun j => (j,i)
  let w : Boundary N := fun e => if e ∈ E then pin b i t e else pin b i s e
  have he : F w = F (pin b i t) := by
    apply hc
    intro j hj k hk
    by_cases hki : k = i
    · subst k
      have hji : j ∈ around U i :=
        mem_around.mpr ⟨(Finset.mem_erase.mp hj).2, adjacent_symm (mem_outside.mp hk).1⟩
      exact ite_eq_left (show (j,i) ∈ E from Finset.mem_image_of_mem _ hji)
    · simp [w, pin, hki]
  have hi : Function.Injective (fun j : Site => (j,i)) := fun _ _ h => congrArg Prod.fst h
  have hd : (∑ e ∈ E, d e.1) = ∑ j ∈ around U i, d j := Finset.sum_image hi.injOn
  rw [← he, ← hd]
  refine telescope E F (fun e => d e.1) (pin b i s) (pin b i t) ?_
  intro e he v
  obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp he
  simpa only [pin, ite_true] using h j hj v

end QFTModel.ONModel3D.StatisticalMechanics.Directional
