module

public import ONModel3D.StatisticalMechanics.Directional.Interaction

/-! Only the exterior endpoints of cut bonds enter the energy.
See ising-ii/random.md, lines 95–110. -/

@[expose] public section
namespace QFTModel.ONModel3D.StatisticalMechanics.Directional

open scoped InnerProductSpace

variable {N : ℕ+} {U : Finset Site} {b b' : Boundary N}

def Agrees (U : Finset Site) (b b' : Boundary N) : Prop :=
  ∀ i ∈ U, ∀ j ∈ outside U i, b (i,j) = b' (i,j)

theorem Agrees.energy_eq (h : Agrees U b b') (σ : SpinConfiguration N) :
    energy U b σ = energy U b' σ := by
  have hs (x y : Site) (ha : x ∈ adjacent y) (hu : x ∈ U ∨ y ∈ U) :
      selected U b σ x y = selected U b' σ x y := by
    by_cases hx : x ∈ U
    · simp [selected, hx]
    · rw [selected, selected, ite_eq_right hx, ite_eq_right hx]
      exact h y (hu.resolve_left hx) x (mem_outside.mpr ⟨ha, hx⟩)
  refine Finset.sum_congr rfl fun e he => ?_
  have ha : target e ∈ adjacent e.1 := mem_adjacent_iff.mpr ⟨e, .inl ⟨rfl, rfl⟩⟩
  have hu := mem_incident.mp he
  rw [term, term, hs _ _ (adjacent_symm ha) hu, hs _ _ ha hu.symm]

theorem agrees_pin_update (U : Finset Site) (i j : Site) (b : Boundary N) (s x : Spin N) :
    Agrees (U.erase i) (pin (Function.update b (i,j) s) i x) (pin b i x) := by
  intro k hk l _
  have hn : (k,l) ≠ (i,j) := fun h => (Finset.mem_erase.mp hk).1 (congrArg Prod.fst h)
  simp only [pin, Function.update_of_ne hn]

theorem fieldSum_sub {i j : Site} (hj : j ∈ outside U i) (b : Boundary N) (s t x : Spin N) :
    fieldSum U (Function.update b (i,j) s) i x - fieldSum U (Function.update b (i,j) t) i x =
      ⟪s.val - t.val, x.val⟫_ℝ := by
  rw [fieldSum, fieldSum, ← Finset.sum_sub_distrib, Finset.sum_eq_single_of_mem j hj]
  · rw [Function.update_self, Function.update_self, ← inner_sub_right, real_inner_comm]
  · intro k _ hk
    have hn : (i,k) ≠ (i,j) := fun h => hk (congrArg Prod.snd h)
    rw [Function.update_of_ne hn, Function.update_of_ne hn, sub_self]

end QFTModel.ONModel3D.StatisticalMechanics.Directional
end
